/-
The 256 states of the cube of resolutions as the stages of a filtration (X l.6976-6984).
-/
import ExoticS4.Paper.Heart.StagedFiltration
import ExoticS4.Paper.Heart.ThroughStateCube

/-!
# The cube of resolutions of `γ_(1,2)` over `γ_(-1,2)` as a staged filtration

`StagedFiltration.exists_distinguished` for the 256 states of the eight crossings of
`γ_(1,2)` stacked on `γ_(-1,2)`, with the widths of the table
`ExoticS4.PageTrace.ThroughState.table`. The hypothesis on the widths of the switched states
is `ExoticS4.PageTrace.ThroughState.width_lt`, proved by enumeration: "every switched state
has smaller width after discarding contractibles" (X 6979–6980).

What remains a hypothesis is the topological identification: that the stack is filtered by
modules indexed by the 256 states, and that the simple factors of the state `v` have width at
most `width v`.
-/

namespace ExoticS4.DGCat.StagedFiltration

open ExoticS4.PageTrace.ThroughState

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- **The cube of `γ_(1,2)` over `γ_(-1,2)`.** If a module is filtered by stages indexed by
the 256 states, the all-through state `0` being the simple `ν` of width `8`, and the factors
of the state `v` having width at most `width v`, then the module has a filtration by shifted
simples in which `ν` occurs once, unshifted, and every other factor is a shift of another
simple. -/
theorem exists_distinguished_cube {M : P.LeftModule} (fac : ℕ → Multiset (ShiftLabel ι))
    (ν : ι) (w : ι → ℕ) (hν : w ν = 8) (h₀ : fac 0 = {(ν, 0, 0)})
    (hfac : ∀ v ∈ List.range 256, ∀ x ∈ fac v, w x.1 ≤ width v)
    (F : StagedFiltration L ((List.range 256).map fac) M) (e : ℤ) :
    ∃ l : Multiset (ShiftLabel ι), SimpleFiltration L false ((ν, 0, 0) ::ₘ l) e M ∧
      ∀ x ∈ l, x.1 ≠ ν :=
  exists_distinguished (List.range 256) 0 fac ν w width
    (List.count_eq_one_of_mem (List.nodup_range) (by simp)) h₀ hfac
    (fun v hv hne => hν ▸ width_lt v hv hne) F e

end ExoticS4.DGCat.StagedFiltration
