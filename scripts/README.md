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

## Headline admission audit

From the repository root, with the pinned dependencies available, build the audit's imports
and run Lean's declaration inventory. `admissions.lean` uses the same axiom collector as
`#print axioms` and traces `sorryAx` back to the declarations that contain it. The command
also lists the projections of project records in the joint witness and supporting interfaces.

```sh
nice -n 10 lake build ExoticS4.Main ExoticS4.Paper.Characters.External \
  ExoticS4.Paper.Characters.PinProjectiveTests \
  ExoticS4.Paper.PlanarHom.TensorModel ExoticS4.Lib.Movie.SphericalLasagna \
  ExoticS4.Lib.Gluing.Khovanov
nice -n 10 lake env lean scripts/admissions.lean > /tmp/exotic-s4-admissions.tsv
```

To regenerate the blueprint table, collect open PR numbers and render the Lean inventory.
Use the revision whose Lean sources were built. For a branch containing only audit changes,
use the audited base revision. Update the paper citations, scoped ownership and PR references
in `render-admissions.py` as assignments change.

```sh
gh pr list -R kim-em/exotic-s4 --state open --limit 200 --json number \
  > /tmp/exotic-s4-admissions-prs.json
python3 scripts/render-admissions.py /tmp/exotic-s4-admissions.tsv \
  /tmp/exotic-s4-admissions-prs.json --revision "$(git rev-parse HEAD)" \
  --date "$(date -u +%F)" > blueprint/admissions.md
```
