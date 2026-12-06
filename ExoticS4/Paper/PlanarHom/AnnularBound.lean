import ExoticS4.Paper.PlanarHom.GradedTransfer

/-!
# The annular bound of Proposition 7.2 and its external input (paper X, lines 3980-4012)

For powers on one annulus, the proof of Proposition 7.2 of "Exotic four-spheres detected by
Khovanov homology" computes the Hom complex by the cut formula as the normalized Hochschild
chains of the graded matching (arc) algebra `H`, relative to its matching idempotents (lines
3980-3984).  A chain of length `r` lies in `h = -r`; every reduced letter has quantum weight at
least one and the coefficient in the cyclic slot has weight at least zero, so chains live in
`h ≤ 0` and `δ = q + h ≥ 0`.

The remaining assertion, that cohomology on `δ = 0` is concentrated at `q = 0`, is equivalent to
the absence of nonzero cycles of length `q` in weight `q > 0`.  The paper obtains it from the
literature (lines 3984-4012):

1. `H` is the matching corner of the positively graded Brundan-Stroppel extended arc algebra
   `K = K^m_m` ([51, Equations (6.7)-(6.8)]);
2. `K` is split quasi-hereditary ([51, Corollary 5.4]), so its Hochschild homology is spanned by
   the scalar identities and vanishes in weight `q > 0`;
3. `K` has no normalized chains of length `q + 1` in weight `q`, so a cycle of length `q` in
   weight `q`, being a boundary, is zero;
4. the normalized chains of the corner embed in those of `K`.

`GComplex.BrundanStroppelBound` is the resulting statement about the annular cut complex.  It is
the single external input of the annular case; everything else in
`AnnularCutModel` is the cut formula and the degree count.  From them we derive the three fields
`hom_h`, `hom_delta`, `end_rank` of the skeleton's `AnnularTheory`
(`AnnularCutModel.cohHLE`, `.cohGE`, `.finrank_Hdeg_zero`), and the concentration at `q = 0`
(`AnnularCutModel.Hdeg_eq_bot`).
-/

namespace ExoticS4

open ExoticS4

variable {k : Type} [Field k]

/-- **The Brundan-Stroppel bound** (external input; paper X, lines 3984-4012, from
[51, Equations (6.7)-(6.8) and Corollary 5.4]).  For `C` the normalized Hochschild chains of the
graded arc algebra relative to its matching idempotents (bar length `r` in `h = -r`, quantum
weight `q`), there is no nonzero cycle of length `q` in weight `q > 0`: on the line
`δ = h + q = 0`, away from `h = 0`, the differential is injective. -/
def GComplex.BrundanStroppelBound (C : GComplex k) : Prop :=
  ∀ h q : ℤ, h + q = 0 → h < 0 → ∀ x ∈ C.deg h q, C.d x = 0 → x = 0

namespace GComplex.BrundanStroppelBound

/-- Maximal-length injectivity in the larger complex detects maximal-length cycles
in a subcomplex, as in X lines 4004–4007. -/
theorem of_injective {A B : GComplex k} {f : GComplex.Hom A B}
    (hf : Function.Injective f.f) (hB : B.BrundanStroppelBound) : A.BrundanStroppelBound := by
  intro h q hδ hh x hx hd
  refine hf ((hB h q hδ hh (f.f x) (f.deg_le h q hx) ?_).trans (map_zero f.f).symm)
  simpa only [LinearMap.comp_apply, hd, map_zero] using (LinearMap.congr_fun f.comm x).symm

/-- At combined degree zero, cohomology vanishing implies differential
injectivity if the preceding homogeneous chain space vanishes (X lines 4001–4004). -/
theorem of_hdeg_eq_bot {C : GComplex k}
    (hchain : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥)
    (hcoh : ∀ h q : ℤ, 0 < q → C.Hdeg h q = ⊥) : C.BrundanStroppelBound := by
  intro h q hδ hh x hx hd
  have hcls : C.cls x hd ∈ C.Hdeg h q := GComplex.mem_Hdeg.2 ⟨x, hd, hx, rfl⟩
  rw [hcoh h q (by omega), Submodule.mem_bot] at hcls
  obtain ⟨y, hy⟩ := (GComplex.cls_eq_zero_iff hd).1 hcls
  obtain ⟨y', hy', hdy'⟩ := GComplex.exists_homogeneous_primitive hx y hy
  rw [hchain (h - 1) q (by omega), Submodule.mem_bot] at hy'
  rw [← hdy', hy', map_zero]

end GComplex.BrundanStroppelBound

/-- **The annular cut complex** of a Hom complex `X` between powers on one annulus (paper X,
lines 3980-3984): a complex `C` quasi-isomorphic to `X` (the cut formula, Theorem F:1.1), with
chains only in `h ≤ 0` (bar length is nonnegative) and in `δ ≥ 0` (reduced letters have weight
at least one, all weights are nonnegative). -/
structure AnnularCutModel (X : GComplex k) where
  /-- The normalized Hochschild chains of the matching algebra. -/
  C : GComplex k
  quasiIso : X.QuasiIsomorphic C
  deg_h : ∀ h q : ℤ, 0 < h → C.deg h q = ⊥
  deg_delta : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥

/-- With no adjacent chains in weight zero, the `(0,0)` chains already compute
`H^{0,0}`. This is independent of any geometric cut comparison (X lines 3980–3984). -/
noncomputable def GComplex.zeroDegreeClassEquiv (C : GComplex k)
    (hnext : C.deg (0 + 1) 0 = ⊥) (hprev : C.deg (0 - 1) 0 = ⊥) :
    C.deg 0 0 ≃ₗ[k] C.Hdeg 0 0 := by
  have hd : ∀ x ∈ C.deg 0 0, C.d x = 0 := by
    intro x hx
    have := C.d_deg 0 0 x hx
    rw [hnext, Submodule.mem_bot] at this
    exact this
  let f : ↥(C.deg 0 0) →ₗ[k] C.H :=
    (Submodule.mkQ _) ∘ₗ ((C.deg 0 0).subtype.codRestrict C.cocycles fun x =>
      LinearMap.mem_ker.2 (hd x.val x.property))
  have hf : ∀ x : ↥(C.deg 0 0), f x = C.cls x.val (hd x.val x.property) := fun _ => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hf] at hx
    obtain ⟨c, hc⟩ := (GComplex.cls_eq_zero_iff _).1 hx
    obtain ⟨c', hc', hdc'⟩ := GComplex.exists_homogeneous_primitive x.property c hc
    rw [hprev, Submodule.mem_bot] at hc'
    rw [Submodule.mem_bot]
    apply Subtype.ext
    rw [← hdc', hc', map_zero]
    rfl
  have hrange : LinearMap.range f = C.Hdeg 0 0 := by
    ext y
    rw [GComplex.mem_Hdeg]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, hd x.val x.property, x.property, rfl⟩
    · rintro ⟨x, hx, hdeg, rfl⟩
      exact ⟨⟨x, hdeg⟩, rfl⟩
  exact LinearEquiv.ofBijective (f.codRestrict _ (fun x => hrange ▸ ⟨x, rfl⟩))
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun y =>
      let ⟨x, hx⟩ := (show y.val ∈ LinearMap.range f from hrange.symm ▸ y.property)
      ⟨x, Subtype.ext hx⟩⟩

/-- The chain-to-cohomology comparison sends a cycle to its own class. -/
theorem GComplex.zeroDegreeClassEquiv_apply (C : GComplex k) (hnext hprev)
    (x : C.deg 0 0) (hx : C.d x = 0) :
    (C.zeroDegreeClassEquiv hnext hprev x).val = C.cls x hx := rfl

/-- Dimension of the isolated identity sector (X 1761–1767). -/
theorem GComplex.finrank_Hdeg_zero_of_adjacent (C : GComplex k)
    (hnext : C.deg (0 + 1) 0 = ⊥) (hprev : C.deg (0 - 1) 0 = ⊥) :
    Module.finrank k ↥(C.Hdeg 0 0) = Module.finrank k ↥(C.deg 0 0) :=
  (C.zeroDegreeClassEquiv hnext hprev).finrank_eq.symm


namespace AnnularCutModel

variable {X : GComplex k} (M : AnnularCutModel X)

omit M in
theorem Hdeg_eq_bot_of_deg {C : GComplex k} {h q : ℤ} (hC : C.deg h q = ⊥) :
    C.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, hx, hdeg, rfl⟩ := GComplex.mem_Hdeg.1 hy
  rw [hC, Submodule.mem_bot] at hdeg
  exact (GComplex.cls_eq_zero_iff hx).2 ⟨0, by rw [map_zero, hdeg]⟩

include M in
/-- Proposition 7.2(1), annular powers: Hom is supported in `h ≤ 0`
(`AnnularTheory.hom_h`). -/
theorem cohHLE : X.CohHLE 0 :=
  (GComplex.QuasiIsomorphic.cohHLE_iff M.quasiIso 0).2 fun h q hh => Hdeg_eq_bot_of_deg (M.deg_h h q hh)

include M in
/-- Proposition 7.2(1), annular powers: Hom is supported in `δ ≥ 0`
(`AnnularTheory.hom_delta`). -/
theorem cohGE : X.CohGE 0 :=
  (GComplex.QuasiIsomorphic.cohGE_iff M.quasiIso 0).2 (GComplex.cohGE_iff.2 fun h q hh =>
    Hdeg_eq_bot_of_deg (M.deg_delta h q hh))

/-- Proposition 7.2(1), annular powers: "On `δ = 0` it is concentrated at `q = 0`", from the
Brundan-Stroppel bound. -/
theorem Hdeg_eq_bot (hBS : M.C.BrundanStroppelBound) {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    X.Hdeg h q = ⊥ := by
  rw [GComplex.QuasiIsomorphic.Hdeg_eq_bot_iff M.quasiIso]
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, hx, hdeg, rfl⟩ := GComplex.mem_Hdeg.1 hy
    exact (GComplex.cls_eq_zero_iff hx).2 ⟨0, by rw [map_zero, hBS h q hq hlt x hdeg hx]⟩
  · exact Hdeg_eq_bot_of_deg (M.deg_h h q hgt)

/-- The part of bidegree `(0, 0)` of the cohomology is the space of chains of length zero and
weight zero: the span of the matching idempotents.  With the count of crossingless matchings
this is `AnnularTheory.end_rank`. -/
theorem finrank_Hdeg_zero :
    Module.finrank k ↥(X.Hdeg 0 0) = Module.finrank k ↥(M.C.deg 0 0) :=
  (GComplex.QuasiIsomorphic.finrank_Hdeg M.quasiIso 0 0).trans
    (M.C.finrank_Hdeg_zero_of_adjacent (M.deg_h (0 + 1) 0 (by omega))
      (M.deg_delta (0 - 1) 0 (by omega)))

end AnnularCutModel

end ExoticS4
