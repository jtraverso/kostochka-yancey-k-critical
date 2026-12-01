#!/usr/bin/env bash
# usage: kc.sh Mod.Name   (compile one module of ky_general through the global lock, write olean)
m=$1
f=$(echo "$m" | tr '.' '/').lean
bash /c/lean/palomar-helpers/lean_locked.sh /c/lean/ky_general env PYTHONIOENCODING=utf-8 python -I /c/lean/palomar-helpers/tools/lrun.py 'C:\lean\ky_general' "$f" "$m" 2>&1 | grep -v '^$' | head -${2:-60}
