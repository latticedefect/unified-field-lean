#!/bin/sh
# scripts/search_tree.sh: search everything on disk in this repository, by every name a thing goes by. The work is in search_tree.py; run it with no
# arguments for how to use it. The names are in docs/SEARCH_VOCABULARY.md.
exec /usr/bin/python3 "$(dirname "$0")/search_tree.py" "$@"
