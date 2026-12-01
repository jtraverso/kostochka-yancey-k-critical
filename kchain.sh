#!/usr/bin/env bash
# usage: kchain.sh Mod1 Mod2 ...  (compile modules in order under ONE global lock, stop at first failure)
bash /c/lean/palomar-helpers/lean_locked.sh /c/lean/ky_general bash /c/lean/palomar-helpers/tools/lchain.sh 'C:\lean\ky_general' "$@"
