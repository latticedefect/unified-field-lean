#!/bin/sh
# The queue lives in scripts/lean_queue.sh. This file only forwards to it for the agents already running, and goes when they end.
exec sh "$(dirname "$0")/../../../../scripts/lean_queue.sh" "$@"
