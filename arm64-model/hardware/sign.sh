#!/bin/sh
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0
#
# sign.sh PROGRAM APP: puts PROGRAM in an app bundle that may turn Apple's x86 mode on, and signs it.
# IDENTITY is the hash of a signing identity, and PROFILE a provisioning profile for it that has
# com.apple.developer.cross-architecture-support. The app is for this Mac only: it isn't notarized.
set -eu
program=$1 app=$2
: "${IDENTITY:?}" "${PROFILE:?}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
security cms -D -i "$PROFILE" > "$work/profile" 2> /dev/null
id=$(/usr/libexec/PlistBuddy -c 'Print :Entitlements:com.apple.application-identifier' "$work/profile")
team=$(/usr/libexec/PlistBuddy -c 'Print :Entitlements:com.apple.developer.team-identifier' "$work/profile")
rm -rf "$app"
mkdir -p "$app/Contents/MacOS"
cp "$program" "$app/Contents/MacOS/run"
cp "$PROFILE" "$app/Contents/embedded.provisionprofile"
head='<?xml version="1.0" encoding="UTF-8"?><plist version="1.0"><dict>'
cat > "$app/Contents/Info.plist" <<P
$head<key>CFBundleIdentifier</key><string>${id#"$team".}</string><key>CFBundleExecutable</key><string>run</string><key>CFBundlePackageType</key><string>APPL</string><key>LSUIElement</key><true/></dict></plist>
P
cat > "$work/entitlements" <<P
$head<key>com.apple.application-identifier</key><string>$id</string><key>com.apple.developer.team-identifier</key><string>$team</string><key>com.apple.developer.cross-architecture-support</key><true/><key>com.apple.security.cs.allow-jit</key><true/></dict></plist>
P
codesign -f -o runtime --timestamp=none -s "$IDENTITY" --entitlements "$work/entitlements" "$app" 2> /dev/null
codesign --verify --strict "$app"
