import ExoticS4.Lib.Homological.DGCat.BarBalance
import ExoticS4.Lib.Strict.TraceModules
import ExoticS4.Paper.PlanarHom.MatchingFlipGrading
import ExoticS4.Paper.PlanarHom.VertexEndSurgery
import ExoticS4.Paper.PlanarHom.VertexSplit

/-!
# The endpoint action at a planar vertex

The two incoming digons at a flip have independent dot labels. Compare the
marked blue sewing with both endpoint actions in the reduced matching disk.
The length-one boundary descends modulo identity letters, and the even
cycles of the two matchings index the vertex circles through the flipped
port (X, lines 4033–4039 and 4073–4085).
-/

noncomputable section

namespace ExoticS4.PlanarHom.VertexEndSurgery

open CategoryTheory Equiv Gl2 TensorProduct
open DGCat

variable {O : Type} [Fintype O] {R k : Type} [CommRing R] [Invertible (2 : R)]
  [Field k] [Algebra k R] {P : Pigments R}

open Classical in
private def circleDots {α : Type} (x : α) (i : Fin 2) : Finset α :=
  if i = 0 then ∅ else {x}

private def diagonalDot (a : Arc P k O) (p : O) (i : Fin 2) :
    (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a :=
  if i = 0 then 𝟙 _ else Arc₀.dot₀ a p

open Classical in
private theorem dotted_pair_eq (hT : Transcendental k P.teeVal)
    (a : Arc P k O) (p q : O)
    (hpq : (⟦p⟧ : Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm))) ≠ ⟦q⟧)
    (i j : Fin 2) :
    Arc₀.dotted₀ hT a a (circleDots ⟦p⟧ i ∪ circleDots ⟦q⟧ j) =
      diagonalDot a p i ≫ diagonalDot a q j := by
  fin_cases i <;> fin_cases j
  · simp [circleDots, diagonalDot, Annular.dotted_empty_id]
  · simpa [circleDots, diagonalDot] using (Arc₀.dot₀_eq_dotted₀_singleton hT a q).symm
  · simpa [circleDots, diagonalDot] using (Arc₀.dot₀_eq_dotted₀_singleton hT a p).symm
  · have h := Arc₀.dotted₀_comp_dot₀ hT a a {⟦p⟧} q
    rw [ite_eq_right (by simpa using hpq.symm), ← Arc₀.dot₀_eq_dotted₀_singleton hT a p] at h
    simpa [circleDots, diagonalDot, Finset.pair_comm] using h.symm

open Classical in
private theorem undotted_comp_pair (hT : Transcendental k P.teeVal)
    (a b : Arc P k O) (p q : O)
    (hmerge : (⟦p⟧ : Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) = ⟦q⟧)
    (i j : Fin 2) :
    (Arc₀.dotted₀ hT a b ∅ ≫ diagonalDot b p i) ≫ diagonalDot b q j =
      if i.val + j.val = 0 then Arc₀.dotted₀ hT a b ∅
      else if i.val + j.val = 1 then Arc₀.dotted₀ hT a b {⟦p⟧} else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [diagonalDot, Arc₀.dotted₀_comp_dot₀, ← hmerge]

private theorem diagonalDot_slide (a b : Arc P k O) (p : O) (i : Fin 2)
    (f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :
    diagonalDot a p i ≫ f = f ≫ diagonalDot b p i := by
  by_cases hi : i = 0 <;> simp [diagonalDot, hi, Arc₀.dot₀_natural]

open Classical in
omit [Fintype O] [Invertible (2 : R)] [Field k] [Algebra k R] in
private theorem digon_circles_ne (a : Arc P k O) {p q : O} (hpq : p ≠ q) :
    (⟦p⟧ : Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm))) ≠ ⟦q⟧ := by
  intro he
  apply hpq
  have hc : (a.perm⁻¹ * a.perm).SameCycle p q := Quotient.exact he
  simpa only [inv_mul_cancel, Perm.sameCycle_one] using hc

open Classical in
omit [Fintype O] [Invertible (2 : R)] [Field k] [Algebra k R] in
private theorem flip_circle_eq [DecidableEq O] (a b : Arc P k O) {p q : O}
    (hflip : b.perm⁻¹ * a.perm = swap p q) :
    (⟦p⟧ : Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) = ⟦q⟧ := by
  apply Quotient.sound
  rw [hflip]
  exact ⟨1, by simp⟩

open Classical in
/-- A closed matching at a straight two-port vertex has a digon at each of
its arcs. Here the two marked digons carry the prescribed dot labels
(X, lines 4033–4039 and 4073–4076). -/
def digonState (hT : Transcendental k P.teeVal) (a : Arc P k O) (p q : O) (i j : Fin 2) :
    (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a :=
  Arc₀.dotted₀ hT a a (circleDots ⟦p⟧ i ∪ circleDots ⟦q⟧ j)

open Classical in
/-- The marked interval sewing, expressed in the dotted-circle basis of
the vertex closure with one four-interval circle (X, lines 4075–4077). -/
def mergedState (hT : Transcendental k P.teeVal) (a b : Arc P k O) (p : O) (i j : Fin 2) :
    (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b :=
  ordinaryMergeCoefficient k i j 0 • Arc₀.dotted₀ hT a b ∅ +
  ordinaryMergeCoefficient k i j 1 • Arc₀.dotted₀ hT a b {⟦p⟧}

open Classical in
/-- The output state of the interval sewing at the reflected end
(X, lines 4030–4039 and 4075–4077). -/
def reflectedMergedState (hT : Transcendental k P.teeVal) (a b : Arc P k O)
    (p : O) (i j : Fin 2) :
    (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b :=
  reflectedMergeCoefficient k i j 0 • Arc₀.dotted₀ hT a b ∅ +
  reflectedMergeCoefficient k i j 1 • Arc₀.dotted₀ hT a b {⟦p⟧}

/-- The dot coefficients agree for the ordinary and reflected port
markings (X, lines 4030–4039 and 4075–4077). -/
theorem reflectedMergedState_eq (hT : Transcendental k P.teeVal)
    (a b : Arc P k O) (p : O) (i j : Fin 2) :
    reflectedMergedState hT a b p i j = mergedState hT a b p i j := by
  simp only [reflectedMergedState, reflectedMergeCoefficient_eq, mergedState]

open Classical in
/-- The left action of the undotted flip on a straight two-port vertex
closure is the marked interval sewing (X, lines 4033–4039 and 4073–4077). -/
theorem digons_comp_flip [DecidableEq O] (hT : Transcendental k P.teeVal)
    (a b : Arc P k O) (p q : O) (hpq : p ≠ q)
    (hflip : b.perm⁻¹ * a.perm = swap p q) (i j : Fin 2) :
    digonState hT a p q i j ≫ Arc₀.dotted₀ hT a b ∅ = mergedState hT a b p i j := by
  rw [digonState, dotted_pair_eq hT a p q (digon_circles_ne a hpq),
    Category.assoc, diagonalDot_slide a b q, ← Category.assoc, diagonalDot_slide a b p,
    undotted_comp_pair hT a b p q (flip_circle_eq a b hflip)]
  fin_cases i <;> fin_cases j <;> simp [mergedState, sewn_ordinary_coefficient]

open Classical in
/-- The right action at the other end of the bar has the same marked merge
coefficient before the sign of the bar face (X, lines 4073–4077). -/
theorem flip_comp_digons [DecidableEq O] (hT : Transcendental k P.teeVal)
    (a b : Arc P k O) (p q : O) (hpq : p ≠ q)
    (hflip : b.perm⁻¹ * a.perm = swap p q) (i j : Fin 2) :
    Arc₀.dotted₀ hT a b ∅ ≫ digonState hT b p q i j = mergedState hT a b p i j := by
  rw [digonState, dotted_pair_eq hT b p q (digon_circles_ne b hpq),
    ← Category.assoc, undotted_comp_pair hT a b p q (flip_circle_eq a b hflip)]
  fin_cases i <;> fin_cases j <;> simp [mergedState, sewn_ordinary_coefficient]

open Classical in
/-- The right module action computes sewing to the two lower arcs
of the chronologically reflected saddle (X, lines 4030–4039 and
4073–4077). -/
theorem flip_comp_reflected_digons [DecidableEq O] (hT : Transcendental k P.teeVal)
    (a b : Arc P k O) (p q : O) (hpq : p ≠ q)
    (hflip : b.perm⁻¹ * a.perm = swap p q) (i j : Fin 2) :
    Arc₀.dotted₀ hT a b ∅ ≫ digonState hT b p q i j = reflectedMergedState hT a b p i j :=
  (flip_comp_digons hT a b p q hpq hflip i j).trans
    (reflectedMergedState_eq hT a b p i j).symm

/-- The output of the simultaneous surgery on two undotted digons
incident to both ports, in the dotted-circle basis (X, lines 4083–4098). -/
def twoPortSewnUndottedState (hT : Transcendental k P.teeVal)
    (a : Arc P k O) (p q : O) :
    (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a :=
  ∑ i : Fin 2, ∑ j : Fin 2, twoPortUndottedCoefficient k i j • digonState hT a p q i j

open Classical in
/-- The composite of the two opposite flips gives the same vector as
the simultaneous sewing at the two ports (X, lines 4083–4098). -/
theorem opposite_flips_eq_twoPortSewn [DecidableEq O] (hT : Transcendental k P.teeVal)
    (a b : Arc P k O) (p q : O) (hpq : p ≠ q) (hflip : b.perm⁻¹ * a.perm = swap p q) :
    Arc₀.dotted₀ hT a b ∅ ≫ Arc₀.dotted₀ hT b a ∅ = twoPortSewnUndottedState hT a p q := by
  rw [Arc₀.opposite_saddles hT hpq hflip, twoPortSewnUndottedState]
  simp [Fin.sum_univ_two, twoPortUndottedCoefficient_eq, digonState, circleDots,
    ← Arc₀.dot₀_eq_dotted₀_singleton, add_comm]

section Normalization

open Strict.Trace

variable {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) {a b : C.Obj}

/-- The endpoint part of the length-one differential on the reduced letter
slot of a two-sided bar. On an identity the two actions cancel in the
same length-zero summand (X, lines 4033–4035 and 4060–4062). -/
def normalizedBarBoundaryOne (m : (M.obj b).V) (x : (L.obj a).V) :
    Reduced C a b →ₗ[k] (barTensor M L).V :=
  (identities C a b).liftQ
    ((barPair M L b).f ∘ₗ TensorProduct.mk k _ _ m ∘ₗ (L.actL a b).flip x -
      (barPair M L a).f ∘ₗ (TensorProduct.mk k _ _).flip x ∘ₗ M.actR a b m) (by
    apply Submodule.span_le.2
    rintro _ ⟨rfl, rfl⟩
    apply LinearMap.mem_ker.2
    change (barPair M L a).f (m ⊗ₜ[k] L.actL a a (C.id a) x) -
      (barPair M L a).f (M.actR a a m (C.id a) ⊗ₜ[k] x) = 0
    rw [L.id_actL, M.actR_id, sub_self])

/-- The endpoint part of the bar differential descends to the reduced
letter on a closed length-one tensor (X, lines 4033–4035 and 4060–4062). -/
theorem normalizedBarBoundaryOne_reduce (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) (hm : (M.obj b).d m = 0) (hf : (C.Hom a b).d f = 0)
    (hx : (L.obj a).d x = 0) :
    normalizedBarBoundaryOne M L m x (reduce C a b f) =
      (barTensor M L).d (crossingWord M L m f x) := by
  rw [crossingWord_boundary M L m f x hm hf hx]
  rfl

end Normalization

open Strict.Trace Gl2.Annular in
/-- An outermost flip survives relative normalization, since it joins
distinct matching objects (X, lines 4033–4035 and 4055–4058). -/
theorem matchingDisk_normalizedFlip_ne_zero {m : ℕ} (hT : Transcendental k P.teeVal)
    (r a b : ExoticS4.Matching m) {p q : ExoticS4.Matching.Evens m} (hpq : p ≠ q)
    (hflip : a.evenPerm b = swap p q) :
    let A := ExoticS4.Matching.toArc P k r a
    let B := ExoticS4.Matching.toArc P k r b
    reduce (matchingDisk hT r) a b (Arc₀.dotted₀ hT A B ∅) ≠ 0 := by
  have hab : a ≠ b := fun h => by
    subst b
    rw [← ExoticS4.Matching.toArc_perm a a P k r, inv_mul_cancel] at hflip
    apply hpq
    simpa using congrArg (fun g : Perm (ExoticS4.Matching.Evens m) => g p) hflip
  dsimp only
  intro hzero
  have hmem := (Submodule.Quotient.mk_eq_zero _).1 hzero
  have hbot := identities_eq_bot (matchingDisk hT r) (a := a) (b := b) hab
  exact (Arc₀.linearIndependent_dotted₀ hT _ _).ne_zero ∅ ((Submodule.mem_bot k).1 (hbot.le hmem))

open Strict.Trace Gl2.Annular in
/-- On the straight two-port vertex modules, the normalized one-letter
bar differential has the marked merge at the retained target matching
and the reflected merge with a minus sign at the retained source
matching (X, lines 4030–4039 and 4073–4077). -/
theorem matchingDisk_normalizedFlipBoundary {m : ℕ} (hT : Transcendental k P.teeVal)
    (r a b : ExoticS4.Matching m) {p q : ExoticS4.Matching.Evens m} (hpq : p ≠ q)
    (hflip : a.evenPerm b = swap p q) (i j u v : Fin 2) :
    let C := matchingDisk hT r
    let L := C.yoneda a
    let M := C.coyoneda b
    let A := ExoticS4.Matching.toArc P k r a
    let B := ExoticS4.Matching.toArc P k r b
    let x : (L.obj a).V := digonState hT A p q i j
    let y : (M.obj b).V := digonState hT B p q u v
    let f : (C.Hom a b).V := Arc₀.dotted₀ hT A B ∅
    normalizedBarBoundaryOne M L y x (reduce C a b f) =
      (barPair M L b).f (y ⊗ₜ[k] mergedState hT A B p i j) -
      (barPair M L a).f (reflectedMergedState hT A B p u v ⊗ₜ[k] x) := by
  let C := matchingDisk hT r
  let L := C.yoneda a
  let M := C.coyoneda b
  let A := ExoticS4.Matching.toArc P k r a
  let B := ExoticS4.Matching.toArc P k r b
  let x := digonState hT A p q i j
  let y := digonState hT B p q u v
  let f := Arc₀.dotted₀ hT A B ∅
  change (barPair M L b).f (y ⊗ₜ[k] (x ≫ f)) - (barPair M L a).f ((f ≫ y) ⊗ₜ[k] x) =
    (barPair M L b).f (y ⊗ₜ[k] mergedState hT A B p i j) -
    (barPair M L a).f (reflectedMergedState hT A B p u v ⊗ₜ[k] x)
  have hab : B.perm⁻¹ * A.perm = swap p q :=
    (ExoticS4.Matching.toArc_perm a b P k r).trans hflip
  rw [digons_comp_flip hT A B p q hpq hab, flip_comp_reflected_digons hT A B p q hpq hab]

end ExoticS4.PlanarHom.VertexEndSurgery

namespace ExoticS4.PlanarHom.Spine.Word

open Equiv Gl2

variable {E : Type*} [DecidableEq E] {S : Spine E}

/-- At an end face, the vertex circle through a foot of the chosen port is
the orbit of that foot under its old and new endpoint matchings. The old
matching acts on the opposite ends of the incident intervals because the
input circles are digons. Thus the same calculation works when the opposite
ends lie at several other ports (X, lines 4073–4085). -/
theorem circ_endFace_iff_pairOrbit {n : ℕ} (w : S.Word) (P : E × Bool)
    (e : Fin (2 * n) ≃ Fin (S.k P.1)) (a b : ExoticS4.Matching n)
    (ha : ∀ i, S.endMap w.bar ⟨P, e i⟩ = ⟨P, e (a.σ i)⟩)
    (hb : ∀ i, S.endMap (S.endFace w.bar P) ⟨P, e i⟩ = ⟨P, e (b.σ i)⟩)
    (x y : Fin (2 * n)) :
    S.Circ (S.endFace w.bar P) ⟨P, e x⟩ ⟨P, e y⟩ ↔
      pairOrbit a.σ b.σ x = pairOrbit a.σ b.σ y := by
  let foot (i : Fin (2 * n)) : S.PFoot := ⟨P, e i⟩
  let face := S.endFace w.bar P
  let orb := pairOrbit a.σ b.σ
  change S.Circ face (foot x) (foot y) ↔ orb x = orb y
  have hfar (i : Fin (2 * n)) : S.endMap face (S.ι (foot i)) = S.ι (foot (a.σ i)) := by
    rw [show S.endMap face (S.ι (foot i)) = S.endMap w.bar (S.ι (foot i)) from
      endMap_congr (Function.update_of_ne (S.ι_edge (foot i)) ..), w.endMap_ι, ha]
  constructor
  · intro h
    have component {z : S.PFoot} (hz : S.Circ face (foot x) z) :
        ∃ i, orb i = orb x ∧ (z = foot i ∨ z = S.ι (foot i)) := by
      induction hz with
      | refl => exact ⟨x, rfl, Or.inl rfl⟩
      | tail _ hstep ih =>
        obtain ⟨i, hi, rfl | rfl⟩ := ih
        · rcases hstep with rfl | rfl
          · exact ⟨i, hi, Or.inr rfl⟩
          · exact ⟨b.σ i, (pairOrbit_apply_of_mem _ _ (right_mem_closure a.σ b.σ) i).trans hi,
              Or.inl (hb i)⟩
        · rcases hstep with rfl | rfl
          · exact ⟨i, hi, Or.inl (S.ι_ι _)⟩
          · exact ⟨a.σ i, (pairOrbit_apply_of_mem _ _ (left_mem_closure a.σ b.σ) i).trans hi,
              Or.inr (hfar i)⟩
    obtain ⟨i, hi, hi' | hi'⟩ := component h
    · have hyi : y = i := e.injective (by
        simpa only [foot, Sigma.mk.inj_iff, heq_eq_eq, true_and] using hi')
      simpa only [hyi] using hi.symm
    · exact (S.ι_edge (foot i) ((congrArg (fun z : S.PFoot => z.1.1) hi').symm)).elim
  · intro h
    have hnear (i : Fin (2 * n)) : S.Circ face (foot i) (foot (b.σ i)) :=
      Relation.ReflTransGen.single (Or.inr (hb i).symm)
    have hother (i : Fin (2 * n)) : S.Circ face (foot i) (foot (a.σ i)) := by
      have h₁ : S.Circ face (foot i) (S.ι (foot i)) :=
        Relation.ReflTransGen.single (Or.inl rfl)
      have h₂ : S.Circ face (S.ι (foot i)) (S.ι (foot (a.σ i))) :=
        Relation.ReflTransGen.single (Or.inr (hfar i).symm)
      have h₃ : S.Circ face (S.ι (foot (a.σ i))) (foot (a.σ i)) :=
        Relation.ReflTransGen.single (Or.inl (S.ι_ι _).symm)
      exact h₁.trans (h₂.trans h₃)
    obtain ⟨g, hg, hgx⟩ := (pairOrbit_eq_iff a.σ b.σ).1 h.symm
    have paths : ∀ i, S.Circ face (foot i) (foot (g i)) ∧ S.Circ face (foot (g i)) (foot i) := by
      clear hgx
      induction hg using Subgroup.closure_induction with
      | mem z hz =>
        rcases Set.mem_insert_iff.1 hz with rfl | hz
        · exact fun i => ⟨hother i, by simpa only [a.σ_σ] using hother (a.σ i)⟩
        · rw [Set.mem_singleton_iff] at hz
          subst z
          exact fun i => ⟨hnear i, by simpa only [b.σ_σ] using hnear (b.σ i)⟩
      | one => exact fun _ => ⟨.refl, .refl⟩
      | mul g h _ _ ihg ihh =>
        exact fun i => ⟨(ihh i).1.trans (ihg (h i)).1, (ihg (h i)).2.trans (ihh i).2⟩
      | inv g _ ih => exact fun i => by simpa using (ih (g⁻¹ i)).symm
    simpa only [hgx] using (paths x).1

/-- The even-foot cycle in the arc algebra indexes the very same vertex
circle after the flip (X, lines 4039–4053 and 4073–4077). -/
theorem circ_endFace_iff_sameCycle {n : ℕ} (w : S.Word) (P : E × Bool)
    (e : Fin (2 * n) ≃ Fin (S.k P.1)) (a b : ExoticS4.Matching n)
    (ha : ∀ i, S.endMap w.bar ⟨P, e i⟩ = ⟨P, e (a.σ i)⟩)
    (hb : ∀ i, S.endMap (S.endFace w.bar P) ⟨P, e i⟩ = ⟨P, e (b.σ i)⟩)
    (x y : ExoticS4.Matching.Evens n) :
    S.Circ (S.endFace w.bar P) ⟨P, e x.val⟩ ⟨P, e y.val⟩ ↔ (a.evenPerm b).SameCycle x y := by
  rw [w.circ_endFace_iff_pairOrbit P e a b ha hb]
  exact ⟨fun h => Quotient.exact ((a.cyclesEvenPermEquiv b).injective h),
    fun h => congrArg (a.cyclesEvenPermEquiv b) (Quotient.sound h)⟩

end ExoticS4.PlanarHom.Spine.Word
