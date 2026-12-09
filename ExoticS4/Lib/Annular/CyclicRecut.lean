module

public import ExoticS4.Lib.Annular.OrientedCore
public import ExoticS4.Lib.Annular.CutCoherence
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# Two-piece annular closure

For the cyclic seam in X l.1752–1759 and 3982–3993, two planar pieces meet in two
boundary sides. The pairing joins both sides using the same arc convention as `PlanarStack`.
The resulting permutation records which arcs continue through the seam. The signed
crossing counts additionally remember the annular direction before applying any
closed planar foam evaluation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.CyclicRecut

open CategoryTheory Equiv Gl2.Tangle
open scoped Web

variable {A B E F : Type}

/-- Match the two copies of each boundary side in `(A ⊕ B) ⊕ (B ⊕ A)`. -/
def banks : Equiv.Perm ((A ⊕ B) ⊕ (B ⊕ A)) where
  toFun
    | .inl (.inl a) => .inr (.inr a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr a) => .inl (.inl a)
  invFun
    | .inl (.inl a) => .inr (.inr a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr a) => .inl (.inl a)
  left_inv := fun x => match x with
    | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl
  right_inv := fun x => match x with
    | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl

/-- Sew the two pieces crosswise at both boundary sides. -/
def web (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) : Web Empty (E ⊕ F) :=
  ((X.tensor Y).reglue banks).reindex (SeamedWeb.closeEmbedding _)

@[simp] theorem next_left_A (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (a : A) :
    (web X Y).next (.inl (X.out (.inl a))) = .inr (Y.next (Y.out (.inr a))) :=
  Web.reglue_next_out (X.tensor Y) banks (.inl (.inl a))

@[simp] theorem next_left_B (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (b : B) :
    (web X Y).next (.inl (X.out (.inr b))) = .inr (Y.next (Y.out (.inl b))) :=
  Web.reglue_next_out (X.tensor Y) banks (.inl (.inr b))

@[simp] theorem next_right_B (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (b : B) :
    (web X Y).next (.inr (Y.out (.inl b))) = .inl (X.next (X.out (.inr b))) :=
  Web.reglue_next_out (X.tensor Y) banks (.inr (.inl b))

@[simp] theorem next_right_A (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (a : A) :
    (web X Y).next (.inr (Y.out (.inr a))) = .inl (X.next (X.out (.inl a))) :=
  Web.reglue_next_out (X.tensor Y) banks (.inr (.inr a))

@[simp] theorem next_left_internal (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F)
    {x : E} (hx : x ∉ Set.range X.out) :
    (web X Y).next (.inl x) = .inl (X.next x) := by
  have h : Sum.inl x ∉ Set.range (X.tensor Y).out := fun ⟨c, hc⟩ =>
    match c with
    | .inl a => hx ⟨a, Sum.inl.inj hc⟩
    | .inr _ => Sum.inr_ne_inl hc
  exact (X.tensor Y).reglue_next_of_notMem banks h

@[simp] theorem next_right_internal (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F)
    {y : F} (hy : y ∉ Set.range Y.out) :
    (web X Y).next (.inr y) = .inr (Y.next y) := by
  have h : Sum.inr y ∉ Set.range (X.tensor Y).out := fun ⟨c, hc⟩ =>
    match c with
    | .inl _ => Sum.inl_ne_inr hc
    | .inr b => hy ⟨b, Sum.inr.inj hc⟩
  exact (X.tensor Y).reglue_next_of_notMem banks h

/-- Moving the marked cut to the opposite boundary side exchanges the two planar pieces. -/
theorem web_rotate (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) :
    (web X Y).relabel (Equiv.sumComm E F) = web Y X := by
  apply Web.ext
  · apply Equiv.ext
    rintro (y | x)
    · by_cases hy : y ∈ Set.range Y.out
      · obtain ⟨b | a, rfl⟩ := hy
        · simp [Web.relabel_next]
        · simp [Web.relabel_next]
      · simp [Web.relabel_next, hy]
    · by_cases hx : x ∈ Set.range X.out
      · obtain ⟨a | b, rfl⟩ := hx
        · simp [Web.relabel_next]
        · simp [Web.relabel_next]
      · simp [Web.relabel_next, hx]
  · exact Function.Embedding.ext fun x => x.elim

/-- The rotated successor follows the same strand into the exchanged summand. -/
theorem next_rotate (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (p : E ⊕ F) :
    (web Y X).next (sumComm E F p) = sumComm E F ((web X Y).next p) := by
  rw [← web_rotate X Y, Web.relabel_next, Equiv.symm_apply_apply]

/-- Close a planar web with two copies of the same boundary. -/
def closeWeb (W : Web (A ⊕ A) E) : Web Empty E :=
  (W.reglue (sumComm A A)).reindex (SeamedWeb.closeEmbedding _)

/-- Closing the remaining seam after stacking gives the simultaneous two-sided closure. -/
theorem closeWeb_stack (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) :
    closeWeb (PlanarStack.web X Y) = web X Y := by
  apply Web.ext
  · apply Equiv.ext
    rintro (x | y)
    · by_cases hx : x ∈ Set.range X.out
      · obtain ⟨a | b, rfl⟩ := hx
        · change ((PlanarStack.web X Y).reglue (sumComm A A)).next
            ((PlanarStack.web X Y).out (.inl a)) = _
          rw [Web.reglue_next_out, next_left_A]
          exact PlanarStack.web_next_out_right X Y (.inr a)
        · rw [next_left_B]
          exact ((PlanarStack.web X Y).reglue_next_of_notMem (sumComm A A)
            (fun ⟨a, ha⟩ => match a with
              | .inl _ => Sum.inl_ne_inr (X.out.injective (Sum.inl.inj ha))
              | .inr _ => Sum.inr_ne_inl ha)).trans
            (PlanarStack.web_next_out_left X Y (.inr b))
      · rw [next_left_internal X Y hx]
        exact ((PlanarStack.web X Y).reglue_next_of_notMem (sumComm A A)
          (fun ⟨a, ha⟩ => match a with
            | .inl a => hx ⟨.inl a, Sum.inl.inj ha⟩
            | .inr _ => Sum.inr_ne_inl ha)).trans
          (PlanarStack.web_next_internal_left X Y x hx)
    · by_cases hy : y ∈ Set.range Y.out
      · obtain ⟨b | a, rfl⟩ := hy
        · rw [next_right_B]
          exact ((PlanarStack.web X Y).reglue_next_of_notMem (sumComm A A)
            (fun ⟨a, ha⟩ => match a with
              | .inl _ => Sum.inl_ne_inr ha
              | .inr _ => Sum.inr_ne_inl (Y.out.injective (Sum.inr.inj ha)))).trans
            (PlanarStack.web_next_out_right X Y (.inl b))
        · change ((PlanarStack.web X Y).reglue (sumComm A A)).next
            ((PlanarStack.web X Y).out (.inr a)) = _
          rw [Web.reglue_next_out, next_right_A]
          exact PlanarStack.web_next_out_left X Y (.inl a)
      · rw [next_right_internal X Y hy]
        exact ((PlanarStack.web X Y).reglue_next_of_notMem (sumComm A A)
          (fun ⟨a, ha⟩ => match a with
            | .inl _ => Sum.inl_ne_inr ha
            | .inr a => hy ⟨.inr a, Sum.inr.inj ha⟩)).trans
          (PlanarStack.web_next_internal_right X Y y hy)
  · exact Function.Embedding.ext fun x => x.elim

section Crossing

/-- The crossing at the first boundary side, oriented in the order `X` then `Y`. -/
def crossingA (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) : E ⊕ F → ℤ := by
  classical
  exact fun
    | .inl x => if ∃ a, X.out (.inl a) = x then -1 else 0
    | .inr y => if ∃ a, Y.out (.inr a) = y then 1 else 0

/-- The crossing at the opposite boundary side, with the same orientation of the annulus. -/
def crossingB (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) : E ⊕ F → ℤ := by
  classical
  exact fun
    | .inl x => if ∃ b, X.out (.inr b) = x then 1 else 0
    | .inr y => if ∃ b, Y.out (.inl b) = y then -1 else 0

/-- The crossing at the second boundary side becomes the first crossing after recutting. -/
theorem crossing_rotate (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (p : E ⊕ F) :
    crossingA Y X (sumComm E F p) = crossingB X Y p :=
  match p with
  | .inl _ | .inr _ => rfl

/-- The integer which is zero on the first piece and one on the second. -/
def piece : E ⊕ F → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- Moving the seam changes the crossing numbers by the difference at the ends of each arc. -/
theorem crossing_sub (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (p : E ⊕ F) :
    crossingA X Y p - crossingB X Y p = piece p - piece ((web X Y).next p) := by
  rcases p with x | y
  · by_cases hx : x ∈ Set.range X.out
    · obtain ⟨a | b, rfl⟩ := hx
      · simp [crossingA, crossingB, piece, Ne.symm]
      · simp [crossingA, crossingB, piece]
    · have ha : ¬∃ a, X.out (.inl a) = x := fun ⟨a, h⟩ => hx ⟨.inl a, h⟩
      have hb : ¬∃ b, X.out (.inr b) = x := fun ⟨b, h⟩ => hx ⟨.inr b, h⟩
      simp [crossingA, crossingB, piece, ha, hb, hx]
  · by_cases hy : y ∈ Set.range Y.out
    · obtain ⟨b | a, rfl⟩ := hy
      · simp [crossingA, crossingB, piece, Ne.symm]
      · simp [crossingA, crossingB, piece]
    · have hb : ¬∃ b, Y.out (.inl b) = y := fun ⟨b, h⟩ => hy ⟨.inl b, h⟩
      have ha : ¬∃ a, Y.out (.inr a) = y := fun ⟨a, h⟩ => hy ⟨.inr a, h⟩
      simp [crossingA, crossingB, piece, ha, hb, hy]

/-- The sum of a crossing function along `n` consecutive arcs. -/
def crossingSum {V : Type} (next : V → V) (crossing : V → ℤ) : ℕ → V → ℤ
  | 0, _ => 0
  | n + 1, p => crossing p + crossingSum next crossing n (next p)

/-- The seam difference telescopes on any path. -/
theorem crossingSum_sub (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (n : ℕ) (p : E ⊕ F) :
    crossingSum (web X Y).next (crossingA X Y) n p -
      crossingSum (web X Y).next (crossingB X Y) n p =
      piece p - piece (((web X Y).next : E ⊕ F → E ⊕ F)^[n] p) := by
  induction n generalizing p with
  | zero => simp [crossingSum]
  | succ n ih =>
    simp only [crossingSum, Function.iterate_succ_apply]
    linarith [crossing_sub X Y p, ih ((web X Y).next p)]

/-- The signed crossings at the opposite side agree with those in the rotated presentation. -/
theorem crossingSum_rotate (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (n : ℕ) (p : E ⊕ F) :
    crossingSum (web Y X).next (crossingA Y X) n (sumComm E F p) =
      crossingSum (web X Y).next (crossingB X Y) n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [crossingSum, crossing_rotate, next_rotate, ih]

/-- Each closed component has the same signed winding at either seam.
The factor `direction` reverses the sign if the component is traversed in the opposite
chosen tangle orientation. -/
theorem winding_eq (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (n : ℕ) (p : E ⊕ F)
    (closed : (((web X Y).next : E ⊕ F → E ⊕ F)^[n]) p = p) (direction : Bool) :
    (if direction then 1 else -1 : ℤ) * crossingSum (web X Y).next (crossingA X Y) n p =
      (if direction then 1 else -1 : ℤ) * crossingSum (web X Y).next (crossingB X Y) n p :=
  congrArg ((if direction then 1 else -1 : ℤ) * ·)
    (sub_eq_zero.mp ((crossingSum_sub X Y n p).trans (by rw [closed, sub_self])))

/-- Recuts preserve the winding of each oriented closed component. -/
theorem winding_rotate (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) (n : ℕ) (p : E ⊕ F)
    (closed : (((web X Y).next : E ⊕ F → E ⊕ F)^[n]) p = p) (direction : Bool) :
    (if direction then 1 else -1 : ℤ) * crossingSum (web X Y).next (crossingA X Y) n p =
      (if direction then 1 else -1 : ℤ) *
        crossingSum (web Y X).next (crossingA Y X) n (sumComm E F p) :=
  (winding_eq X Y n p closed direction).trans
    (congrArg ((if direction then 1 else -1 : ℤ) * ·) (crossingSum_rotate X Y n p).symm)

end Crossing

section Foam

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- Close the common remaining boundary of a stacked foam. -/
abbrev closeSeam : FoamCat P k (A ⊕ A) ⥤ FoamCat P k Empty :=
  FoamCat.reglue (sumComm A A) ⋙ FoamCat.reindex (SeamedWeb.closeEmbedding _)

/-- Close both boundary sides by the planar foam functors. -/
abbrev glue : FoamCat P k ((A ⊕ B) ⊕ (B ⊕ A)) ⥤ FoamCat P k Empty :=
  FoamCat.reglue banks ⋙ FoamCat.reindex (SeamedWeb.closeEmbedding _)

/-- The sewn foam generator underlying the two-piece annular presentation. -/
abbrev obj (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A)) : FoamCat P k Empty :=
  ⟨X.E ⊕ Y.E, web X.web Y.web, X.shift + Y.shift⟩

/-- Close two planar foam morphisms along both boundary sides. -/
def map {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') : obj X Y ⟶ obj X' Y' :=
  glue.map (FoamCat.tensorHom f g)

/-- Two-piece closure respects identity foams, interchange, and addition. -/
def pairing : Pairing (FoamCat P k (A ⊕ B)) (FoamCat P k (B ⊕ A)) (FoamCat P k Empty) where
  obj := obj
  map := map
  map_id X Y := (congrArg glue.map (FoamCat.tensor.map_id X Y)).trans (glue.map_id _)
  map_comp f f' g g' := (congrArg glue.map (FoamCat.tensor.map_comp f f' g g')).trans
    (glue.map_comp _ _)
  map_add_left f f' g := (congrArg glue.map (FoamCat.tensor.map_add_left f f' g)).trans
    glue.map_add
  map_add_right f g g' := (congrArg glue.map (FoamCat.tensor.map_add_right f g g')).trans
    glue.map_add

/-- The degree-zero relabelling cylinder compares the two closed foam generators. -/
def rotate (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A)) : obj X Y ≅ obj Y X where
  hom := FoamCat.homMk ((web X.web Y.web).relabelMat (sumComm X.E Y.E)) (by
    have h := IsFoam.relabel (P := P) (k := k) (web X.web Y.web) (sumComm X.E Y.E)
    rw [web_rotate] at h
    exact h.of_eq (show (0 : ℤ) = (Y.shift + X.shift) - (X.shift + Y.shift) by omega))
  inv := FoamCat.homMk ((web X.web Y.web).relabelMat (sumComm X.E Y.E)).transpose (by
    have h := IsFoam.relabel (P := P) (k := k)
      ((web X.web Y.web).relabel (sumComm X.E Y.E)) (sumComm X.E Y.E).symm
    rw [← Web.transpose_relabelMat, Web.relabel_relabel_symm, web_rotate] at h
    exact h.of_eq (show (0 : ℤ) = (X.shift + Y.shift) - (Y.shift + X.shift) by omega))
  hom_inv_id := FoamCat.hom_ext ((web X.web Y.web).relabelMat_mul_transpose (sumComm X.E Y.E))
  inv_hom_id := FoamCat.hom_ext (by
    have h := (web X.web Y.web).transpose_mul_relabelMat (sumComm X.E Y.E) (R := R)
    rwa [web_rotate] at h)

/-- Matrix entries of the actual closure are projected to the states of the sewn web. -/
theorem map_val_apply {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : X.E ⊕ Y.E → Bool) (τ : X'.E ⊕ Y'.E → Bool) :
    (map f g).val σ τ = Web.chi ((web X.web Y.web).Adm σ) *
      (f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr)) := by
  change ((web X.web Y.web).proj ⬝ Web.tmul f.val g.val) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.tmul_apply]

/-- Closing a planar stack gives the same matrix as closing both sides simultaneously. -/
theorem closeSeam_map_stack {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : X.E ⊕ Y.E → Bool) (τ : X'.E ⊕ Y'.E → Bool) :
    (closeSeam.map (PlanarStack.map f g)).val σ τ = (map f g).val σ τ := by
  let stacked : Matrix (X.E ⊕ Y.E → Bool) (X'.E ⊕ Y'.E → Bool) R :=
    (PlanarStack.map f g).val
  change ((closeWeb (PlanarStack.web X.web Y.web)).proj ⬝ stacked) σ τ = _
  have hstacked : stacked σ τ = Web.chi ((PlanarStack.web X.web Y.web).Adm σ) *
      (f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr)) :=
    PlanarStack.map_val_apply f g σ τ
  rw [Web.proj, Matrix.diagonal_mul, hstacked, map_val_apply f g σ τ]
  by_cases h : (closeWeb (PlanarStack.web X.web Y.web)).Adm σ
  · have hstack : (PlanarStack.web X.web Y.web).Adm σ :=
      (Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1
    rw [← closeWeb_stack, Web.chi_pos h, Web.chi_pos hstack, one_mul]
  · rw [← closeWeb_stack, Web.chi_neg h, zero_mul, zero_mul]

omit [Invertible (2 : R)] in
private theorem relabel_mul_apply {C E' I : Type} [Fintype E'] [DecidableEq E']
    (W : Web C E) (e : E ≃ E') (M : Matrix (E' → Bool) I R) (σ : E → Bool) (τ : I) :
    ((W.relabelMat e : Matrix _ _ R) ⬝ M) σ τ = Web.chi (W.Adm σ) * M (σ ∘ e.symm) τ := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e.symm)]
  · by_cases hA : W.Adm σ <;> simp [Web.relabelMat, Web.chi, hA, Function.comp_def]
  · intro b _ hb
    have hne : b ∘ e ≠ σ := fun h => hb (by ext x; simpa using congrFun h (e.symm x))
    simp [Web.relabelMat, Web.chi, hne]
  · simp

/-- Renaming the two closed pieces transports the matrix of the sewn foam. -/
theorem map_rotate_val {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : X.E ⊕ Y.E → Bool) (τ : Y'.E ⊕ X'.E → Bool) :
    (map g f).val (σ ∘ (sumComm X.E Y.E).symm) τ =
      (map f g).val σ (τ ∘ sumComm X'.E Y'.E) := by
  rw [map_val_apply, map_val_apply]
  have ha : (web Y.web X.web).Adm (σ ∘ (sumComm X.E Y.E).symm) ↔
      (web X.web Y.web).Adm σ := by
    rw [← web_rotate X.web Y.web, Web.relabel_adm]
    simp [Function.comp_def]
  rw [Web.chi_congr ha]
  exact congrArg (Web.chi ((web X.web Y.web).Adm σ) * ·) (mul_comm _ _)

/-- The recut cylinder is natural for pairs of actual foam morphisms. -/
theorem rotate_natural {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (rotate X Y).hom ≫ map g f = map f g ≫ (rotate X' Y').hom := by
  apply FoamCat.hom_ext
  ext (σ : X.E ⊕ Y.E → Bool) (τ : Y'.E ⊕ X'.E → Bool)
  let forward : Matrix (X.E ⊕ Y.E → Bool) (X'.E ⊕ Y'.E → Bool) R := (map f g).val
  let rotated : Matrix (Y.E ⊕ X.E → Bool) (Y'.E ⊕ X'.E → Bool) R := (map g f).val
  change ((web X.web Y.web).relabelMat (sumComm X.E Y.E) ⬝ rotated) σ τ =
    (forward ⬝ (web X'.web Y'.web).relabelMat (sumComm X'.E Y'.E)) σ τ
  rw [relabel_mul_apply (web X.web Y.web) (sumComm X.E Y.E) rotated σ τ,
    Web.mul_relabelMat_apply (web X'.web Y'.web) (sumComm X'.E Y'.E) forward σ τ]
  dsimp only [forward, rotated]
  rw [map_rotate_val f g σ τ]
  by_cases hz : (map f g).val σ (τ ∘ sumComm X'.E Y'.E) = 0
  · rw [hz, mul_zero, zero_mul]
  · have hs := (map f g).property.supported σ (τ ∘ sumComm X'.E Y'.E) hz
    rw [Web.chi_pos hs.1, Web.chi_pos hs.2.1, one_mul, mul_one]

/-- Moving across the two boundary sides in succession gives the inverse cylinder. -/
theorem rotate_hom_reverse (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A)) :
    (rotate Y X).hom = (rotate X Y).inv := by
  apply FoamCat.hom_ext
  change (web Y.web X.web).relabelMat (sumComm Y.E X.E) =
    ((web X.web Y.web).relabelMat (sumComm X.E Y.E)).transpose
  rw [Web.transpose_relabelMat, web_rotate]
  rfl

end Foam

end ExoticS4.Annular.CyclicRecut
