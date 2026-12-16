#!/usr/bin/env bash
# Compatibility entry point. The flake fetches both pinned sources itself.
set -euo pipefail
cd "$(dirname "$0")/../.."
exec nix run .#check-ictac
