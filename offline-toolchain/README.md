# Offline Mathlib CLI bundle

Generic pinned Lean/Mathlib environment. This branch builds dependencies and public smoke checks only. The original project on main is unchanged. Download all offline-v2-part-NN artifacts from one successful run. Restore using tools/restore-offline-v2.sh, then use tools/init-local-workspace.sh to test the included smoke project. Never mix bundles or alter pins in a proof workspace. The bundle is a CLI overlay, not a native SDK.
