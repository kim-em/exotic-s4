/-
The 256 states of the cube of resolutions as the stages of a filtration (X l.6975-6984).
-/
import ExoticS4.Paper.PageEstimate.SupportDerivation
import ExoticS4.Paper.Heart.ThroughStateCube

/-!
# The cube of resolutions of `γ_(1,2)` over `γ_(-1,2)` in a crossing step

Lemma X:11.4 filters a positive stack by the states of its cube of resolutions. For the stack
of `γ_(1,2)` on `γ_(-1,2)` on the four-holed sphere there are eight crossings, the all-through
state is four parallel copies of `c_C`, and the widths of the 256 states are those of the
table `ExoticS4.PageTrace.ThroughState.table`. The hypothesis of the lemma on the widths,
"every switched state has smaller width after discarding contractibles" (X 6977–6978), is
`ExoticS4.PageTrace.ThroughState.width_lt`, proved by enumeration.

* `ThroughStateCube L X t`: **the topological identification**, a hypothesis. The module of
  the stack `X` is filtered by modules indexed by the 256 states. The simple factors of the
  all-through state are the multiset `t`, of width `8`, and simples of smaller width. The
  simple factors of a switched state `v` have width at most `width v`.
* `ThroughStateCube.stackFactors`: this gives the field `pos` of a `CrossingStep` whose
  positive stack is `X`, once the placements of the simples of width less than `8` are built
  from tests of smaller intersection.
* `SwitchedStateCube L M`, `SwitchedStateCube.negFactors`: the same for the corresponding
  negative stack (X 7064–7068). The fiber `M` of the projection to the through power is
  filtered by modules indexed by the 255 switched states, and this gives the fields
  `neg_filtration` and `neg_small` of a `CrossingStep`.
-/

namespace ExoticS4.PageCalculation

open DGCat ExoticS4.PageTrace.ThroughState

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

/-- **The cube of resolutions of the stack of `γ_(1,2)` on `γ_(-1,2)`** (Lemma X:11.4,
X 6975–6979, 6985–6986, 7006–7007, 7061–7063), for an object `X` of the page category and a
multiset `t` of shifted simples. This is the topological identification of the stack with its
cube, and it is a hypothesis.

"A switch replaces a through smoothing by the other smoothing. […] every switched state has
smaller width after discarding contractibles. Width is minimal intersection with the node on
the page" (X 6975–6979). The states are numbered as in
`ExoticS4.PageTrace.ThroughState.table`: the state `v` is switched at the crossing `c` when
`v.testBit c`, and `0` is the all-through state. -/
structure ThroughStateCube {P : DGCat k} {ι : Type} (L : ι → P.Obj) (X : P.Obj)
    (t : Multiset (ShiftLabel ι)) where
  /-- The shifted simples that filter the state `v`, after delooping its contractible circles
  ("Delooping a contractible gives shifts `(0, ±1)`", X 7006) and filtering its powers by
  simples. -/
  fac : ℕ → Multiset (ShiftLabel ι)
  /-- The width of a simple: its "minimal intersection with the node on the page"
  (X 6978–6979). -/
  w : ι → ℕ
  /-- The module of the stack is filtered by the modules of the 256 states, each filtered by
  its shifted simples. No order of the states is used. -/
  filtration : StagedFiltration L ((List.range 256).map fac) (P.yoneda X)
  /-- The factors of the all-through state other than `t`. -/
  rest : Multiset (ShiftLabel ι)
  /-- The all-through state is filtered by `t` and by `rest`. -/
  through : fac 0 = t + rest
  /-- The factors `t` have the width of the four through circles. -/
  through_width : ∀ x ∈ t, w x.1 = 8
  /-- "The quotient `∇(r)/L(r)` has smaller weights since the top factor occurs once"
  (X 7061). -/
  rest_width : ∀ x ∈ rest, w x.1 < 8
  /-- "filtering their powers by simples cannot increase width" (X 7062–7063): the simples of
  a switched state `v` have width at most `width v`. -/
  fac_width : ∀ v ∈ List.range 256, v ≠ 0 → ∀ x ∈ fac v, w x.1 ≤ width v

variable {G : PageTestGeometry R pt} {T : R.RightModule}

/-- **The factors of the stack of `γ_(1,2)` on `γ_(-1,2)`** (X 6983–6984, 7562–7563): from the
cube of resolutions and the table of widths, the stack has a finite filtration by `t` and by
shifts of simples of width less than `8`. If the module (11.3) of the placement of every
simple of width less than `8` is built from tests of labels of smaller intersection than `l`,
this is the field `pos` of a `CrossingStep`. -/
theorem ThroughStateCube.stackFactors {P : DGCat k} {ι : Type} {L : ι → P.Obj} {X : P.Obj}
    {t : Multiset (ShiftLabel ι)} (c : ThroughStateCube L X t) {place : P.DGFunctor G.C}
    {l : G.Label}
    (small : ∀ μ, c.w μ < 8 →
      Series (SmallerFactor G T l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    StackFactors G T place L l t X := by
  obtain ⟨F, hw⟩ := StagedFiltration.exists_factors (List.range 256) 0 c.fac t c.rest c.w width 8
    (List.count_eq_one_of_mem List.nodup_range (by simp)) c.through c.rest_width c.fac_width
    width_lt c.filtration 0
  refine ⟨_, 0, F, fun x hx => ⟨fun y hy hxy => ?_, small _ (hw x hx)⟩⟩
  have h1 := hw x hx
  have h2 := c.through_width y hy
  rw [hxy] at h1
  omega

/-- **The switched states of the corresponding negative stack** (X 7064–7068), for the fiber
`M` of the projection of the stack to its through power: "For the corresponding negative
stack the through state comes first. We can project the stack onto the entire through power.
[…] Filtering the fiber by switched states in the cube of resolutions forces all factors in
both degrees to have smaller width." The negative stack has the projection of the stack of
`γ_(1,2)` on `γ_(-1,2)` with the two levels exchanged, so its states are those of
`ExoticS4.PageTrace.ThroughState.table`, numbered in the same way. This is the topological
identification of the fiber with the cube of the switched states, and it is a hypothesis. -/
structure SwitchedStateCube {P : DGCat k} {ι : Type} (L : ι → P.Obj) (M : P.LeftModule) where
  /-- The shifted simples that filter the state `v`, after delooping its contractible circles
  and filtering its powers by simples. -/
  fac : ℕ → Multiset (ShiftLabel ι)
  /-- The width of a simple: its "minimal intersection with the node on the page"
  (X 6978–6979). -/
  w : ι → ℕ
  /-- The fiber is filtered by the modules of the 255 switched states, each filtered by its
  shifted simples. No order of the states is used. -/
  filtration : StagedFiltration L (((List.range 256).erase 0).map fac) M
  /-- "filtering their powers by simples cannot increase width" (X 7062–7063): the simples of
  a switched state `v` have width at most `width v`. -/
  fac_width : ∀ v ∈ List.range 256, v ≠ 0 → ∀ x ∈ fac v, w x.1 ≤ width v

/-- **The factors of the fiber of the projection of the negative stack** (X 7064–7068,
7565–7567): from the cube of the switched states and the table of widths, the fiber has a
finite filtration by shifts of simples of width less than `8`. If the module (11.3) of the
placement of every simple of width less than `8` is built from tests of labels of smaller
intersection than `l`, these are the fields `neg_filtration` and `neg_small` of a
`CrossingStep`. -/
theorem SwitchedStateCube.negFactors {P : DGCat k} {ι : Type} {L : ι → P.Obj}
    {M : P.LeftModule} (c : SwitchedStateCube L M) {place : P.DGFunctor G.C} {l : G.Label}
    (small : ∀ μ, c.w μ < 8 →
      Series (SmallerFactor G T l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    ∃ (negFactors : Multiset (ShiftLabel ι)) (e : ℤ), SimpleFiltration L false negFactors e M ∧
      ∀ x ∈ negFactors,
        Series (SmallerFactor G T l) 0 (vacuumHom G.vacuum (place.obj (L x.1))) := by
  refine ⟨_, 0, c.filtration.simpleFiltration 0, fun x hx => small _ ?_⟩
  obtain ⟨m, hm, hxm⟩ := StagedFiltration.exists_mem_of_mem_sum hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  have hv' := (List.nodup_range.mem_erase_iff).1 hv
  exact (c.fac_width v hv'.2 hv'.1 x hxm).trans_lt (width_lt v hv'.2 hv'.1)

end ExoticS4.PageCalculation
