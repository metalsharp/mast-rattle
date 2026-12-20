#!/bin/sh
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0
#
# sail.sh: builds build/sail/execute, which does with Arm's specification what hardware/run.c does with the
# processor. `SPEC=1 check.sh ...` then compares the model with it.
#
# The specification is https://github.com/rems-project/sail-arm, under the BSD 3-Clause Clear licence, and it
# isn't part of this repository. $SAIL_ARM is where it is. GMP has to be installed ($GMP, by default Homebrew's).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
sail_arm=${SAIL_ARM:-$here/../../../build/sail-arm/src}
gmp=${GMP:-/opt/homebrew}
out=$here/lean/.lake/build/sail
snapshot=$sail_arm/arm-v9.4-a/snapshots/c/armv9.c.gz
[ -f "$snapshot" ] || { echo "no specification at $sail_arm" >&2; exit 2; }
mkdir -p "$out"
compile() { clang "-I$here/sail" "-I$out" "-I$gmp/include" "$@"; }

if [ ! -f "$out/armv9.o" ] || [ "$snapshot" -nt "$out/armv9.o" ] || [ "$here/sail/sail.h" -nt "$out/armv9.o" ]; then
  : > "$out/rts.h"
  : > "$out/elf.h"
  # The monitor's two functions are execute.c's, so the file's own get other names. One assertion goes: the file is
  # older than the Sail source beside it, and there `Reduce` refused halves of 8 bits, so addv of bytes failed.
  gzip -dc "$snapshot" | sed -E \
    -e 's/^(bool|unit) (zIsExclusiveLocal|zMarkExclusiveLocal)(\(.*\))$/\1 unused_\2\3/' \
    -e 's/= sail_assert\([a-z0-9]+, "src\/v8_base\.sail:30795\.306-30795\.307"\)/= UNIT/' \
    -e 's/^int main\(/int unused_main(/' > "$out/armv9.c"
  [ "$(grep -cE '^(bool|unit) unused_z(Is|Mark)ExclusiveLocal' "$out/armv9.c")" -eq 2 ]
  [ "$(gzip -dc "$snapshot" | grep -c 'v8_base.sail:30795.306-30795.307')" -eq 1 ]
  ! grep -q 'v8_base.sail:30795.306-30795.307' "$out/armv9.c"
  {
    for type in ProcState FullAddress; do sed -n "/^struct z$type {\$/,/^};/p" "$out/armv9.c"; done
    sed -n '/^enum zPASpace {/p' "$out/armv9.c"
    sed -n '/^enum kind_zexception {/p' "$out/armv9.c"
  } > "$out/types"
  {
    sed -n '/^enum/p' "$out/types"
    sed '/^enum/d' "$out/types"
    echo 'struct zexception { enum kind_zexception kind; };  // and more, which execute.c leaves alone'
    echo 'extern struct zProcState zPSTATE;'
    echo 'extern struct { size_t len; lbits *data; } z_Z;'
    echo 'struct zTTBR0_EL1_Type { lbits zbits; };'
    echo 'unit zTTBR0_EL1_write(struct zTTBR0_EL1_Type);'
    echo 'extern struct zexception *current_exception;'
    echo 'extern bool have_exception;'
    echo 'extern sail_int zSEE;'
    echo 'void model_init(void);'
    echo 'unit z__InitSystem(unit);'
    echo 'unit z__TopLevel(unit);'
    i=0
    while [ $i -le 30 ]; do echo "extern uint64_t zR$i;"; i=$((i + 1)); done
    echo 'extern uint64_t z_PC, zVBAR_EL1, zELR_EL1;'
    for r in SP_EL0 FPCR FPSR SCR_EL3 HCR_EL2 HCRX_EL2 CPTR_EL3 CPTR_EL2 MDCR_EL3 MDCR_EL2 MDSCR_EL1 CPACR_EL1 \
             SCTLR_EL1 MAIR_EL1 TCR_EL1 ESR_EL1; do
      # Each is a structure of one number, or the number.
      if grep -qE "^struct z${r}_Type z$r;" "$out/armv9.c"; then :
      elif grep -qE "^uint64_t z$r;" "$out/armv9.c"; then :
      else echo "no $r in the specification" >&2; exit 2; fi
      echo "extern struct { uint64_t zbits; } z$r;"
    done
  } > "$out/declarations.h"
  compile -O1 -w -fbracket-depth=4096 -c "$out/armv9.c" -o "$out/armv9.o"
fi
compile -O2 -Wall "$here/sail/execute.c" "$out/armv9.o" "$gmp/lib/libgmp.a" -o "$out/execute"
