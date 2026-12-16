- name: Typecheck all modules (continue on failure to report all errors)
        run: |
          set -uo pipefail
          export LEAN_PATH="$(pwd)"
          status=0
          {
            for target in \
              "ZeroRegimentCalculus.lean:ZeroRegimentCalculus.olean" \
              "ZeroRegimentOperatorTheory.lean:ZeroRegimentOperatorTheory.olean" \
              "ZeroRegimentMetricGeometry.lean:ZeroRegimentMetricGeometry.olean" \
              "ZeroRegimentCombinatorics.lean:ZeroRegimentCombinatorics.olean" \
              "collatz/ZeroRegimentCollatz.lean:collatz/ZeroRegimentCollatz.olean" \
              "collatz/ZeroRegimentCylinder.lean:collatz/ZeroRegimentCylinder.olean" \
              "collatz/ZeroRegimentBitLock.lean:collatz/ZeroRegimentBitLock.olean" \
              "collatz/ZeroRegimentCarry.lean:collatz/ZeroRegimentCarry.olean"; do
              file="${target%%:*}"
              olean="${target##*:}"
              echo "=== $file ==="
              if ! lean -o "$olean" "$file"; then
                status=1
              fi
            done
            exit $status
          } 2>&1 | tee lean_output.txt
