# Reproducing the proof and paper

With Nix and `devenv` installed, run these commands from the repository root.
The first run needs network access for Nix packages, Lean and Lake dependencies.

```sh
devenv shell -- np5-cache
devenv shell -- np5-check
```

`np5-cache` fetches precompiled Mathlib modules for the imports used by this
project. Run it on a fresh checkout or after changing dependencies. It is
optional if the dependencies are already built.

`np5-check` builds the Lean targets and `paper/main.pdf`, runs
`scripts/check_problem_five.lean` and executes the four Python checks from
Section 12 of the paper. Use `devenv shell -- np5-build` for just the Lean
and PDF builds.

For interactive work, run `devenv shell` and use `lake build`,
`typst compile paper/main.typ` or the `np5-*` commands directly. On Linux with user namespaces
available, `scripts/verify-comparator.sh` runs the separate kernel replay using
Bubblewrap. It shares the same Mathlib download step.

## Versions and storage

The environment was tested with devenv 2.4.0 on x86-64 Linux. `devenv.yaml`
and `devenv.lock` pin the devenv modules and Nixpkgs. Elan reads the Lean
version from `lean-toolchain` through `ELAN_TOOLCHAIN` (4.36.0).
`lake-manifest.json` pins Mathlib and its dependencies. Typst 0.15.1 uses
its embedded fonts and the hash-checked Arkheion 0.1.3 package from Nix.

| Variable | Location inside the shell |
| --- | --- |
| `ELAN_HOME` | `.lake/elan` for Lean toolchains and project-local Elan settings |
| `LAKE_CACHE_DIR` | `.lake/cache` for Lake artifacts |
| `MATHLIB_CACHE_DIR` | `.lake/mathlib-cache` for downloaded Mathlib archives |
| `TYPST_PACKAGE_PATH` | A Nix store directory containing Arkheion |

The `.lake` paths are absolute paths rooted at this checkout. Removing the
whole `.lake` directory also removes the local Lean installation. To rebuild
only this project's outputs, remove just `.lake/build` before running `np5-build`.
