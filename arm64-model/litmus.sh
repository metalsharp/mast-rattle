#!/bin/sh
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0
#
# litmus.sh [ROUNDS]: runs small programs of several threads on this processor, and checks that the model of its
# memory allows all they did. With IDENTITY and PROFILE (see hardware/sign.sh) it also does so in Apple's x86
# mode, and compares the instructions in that mode.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
build=$here/lean/.lake/build rounds=${1:-2000}
(cd "$here/lean" && lake build > "$build/log" 2>&1) || { grep -A9 error "$build/log" >&2; exit 2; }
"$build/bin/arm64-litmus" source > "$build/litmus-tests.h"
clang -O2 -Wall -mmacosx-version-min=27.0 -I"$build" "$here/hardware/litmus.c" -o "$build/litmus"
"$build/litmus" "$rounds" > "$build/seen"
"$build/bin/arm64-litmus" check < "$build/seen"
[ -n "${IDENTITY:-}" ] || exit 0
echo "In the x86 mode:"
"$here/hardware/sign.sh" "$build/litmus" "$build/litmus.app"
"$build/litmus.app/Contents/MacOS/run" "$rounds" compat > "$build/seen-tso"
"$build/bin/arm64-litmus" check tso < "$build/seen-tso"
clang -O1 -Wall -mmacosx-version-min=27.0 "$here/hardware/run.c" "$here/hardware/enter.s" -o "$build/run-x86"
"$here/hardware/sign.sh" "$build/run-x86" "$build/run-x86.app"
COMPAT=1 RUN="$build/run-x86.app/Contents/MacOS/run" "$here/check.sh" all "${COUNT:-2000000}" 11
