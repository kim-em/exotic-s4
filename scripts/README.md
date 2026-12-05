# Environment lint

Run from the repository root:

```sh
python3 scripts/generate-lint-imports.py
lake build
lake lint
```

`ExoticS4/CILint.lean` is a generated import module, separate from `ExoticS4.lean`.
It lets the Batteries driver inspect every declaration in one environment instead
of reloading overlapping environments for each globbed module. Regenerate it when
adding, renaming, or removing modules. CI always regenerates it before Build so
that newly added modules are checked automatically.

Existing environment-linter violations are listed individually in `nolints.json`;
new violations fail CI. Theorems containing `sorry` remain permitted scaffolding.
After fixing existing violations, regenerate imports, build, and run
`lake lint -- --update`, then `lake lint` to verify. The update command may exit
with status 1 while recording new violations. Review the baseline diff rather
than accepting new exceptions without checking whether they are trivial to fix.

CI sets `LAKE_CACHE_DIR` to `.lake/packages/.lake-cache` so the manifest-keyed
package cache includes Tau Ceti's downloaded artifacts as well as its sources.
Before compiling the project, `check-dependency-cache.py` restores all directly
imported Mathlib/Tau Ceti modules using `lake --no-build build`; a missing artifact
fails CI instead of starting a dependency source build.
