#!/bin/sh
# KCHECK wrapper for stack.sh: runs the owner's ufa_baremetal K-invariant auditor on a .s file.
# usage: KCHECK=/home/user/stack/tools/asm/kcheck.sh ./stack.sh asm   (stack.sh calls "$KCHECK" --summary FILE.s)
# UFA_BAREMETAL_ROOT: directory that contains the ufa_baremetal package (default: the owner's 2026-12-02 upload).
R=${UFA_BAREMETAL_ROOT:-/home/user/owner-uploads/2026-12-02b/57de9249-ufa_baremetal}
exec python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); from ufa_baremetal.cli import main; sys.exit(main(sys.argv[2:]))' "$R" "$@"
