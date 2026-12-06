module

public import ExoticS4.Lib.Homological.Hochschild.CyclicContraction
public import ExoticS4.Lib.Homological.Hochschild.Evaluation
public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Functoriality of positive cyclic chains

A dg functor sends all homogeneous arrows of bidegree `(0,q)` to arrows of the
same bidegree. It therefore acts on the positive cyclic cut chains in X
l.3982–3993. The action is defined before imposing multilinearity and commutes
with both parts of the cyclic differential in every bar length.
-/

@[expose] public noncomputable section

namespace ExoticS4.Hochschild

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k} (F : DGFunctor C D)

/-- Apply the functor to the actual homogeneous arrow, retaining its weight. -/
def Arrow.map {a b : C.Obj} (f : Arrow C a b) : Arrow D (F.obj a) (F.obj b) :=
  ⟨f.weight, (F.map a b).f f.val, (F.map a b).deg_le _ _ f.homogeneous⟩

@[simp] theorem Arrow.map_weight {a b : C.Obj} (f : Arrow C a b) :
    (f.map F).weight = f.weight := rfl

@[simp] theorem Arrow.map_comp {a b c : C.Obj} (f : Arrow C a b) (g : Arrow C b c) :
    (f.comp g).map F = (f.map F).comp (g.map F) :=
  Arrow.ext rfl (F.map_comp a b c f.val g.val)

@[simp] theorem Arrow.map_add {a b : C.Obj} (f g : Arrow C a b) (h : f.weight = g.weight) :
    (f.add g h).map F = (f.map F).add (g.map F) h :=
  Arrow.ext rfl ((F.map a b).f.map_add f.val g.val)

@[simp] theorem Arrow.map_smul {a b : C.Obj} (r : k) (f : Arrow C a b) :
    (f.smul r).map F = (f.map F).smul r :=
  Arrow.ext rfl ((F.map a b).f.map_smul r f.val)

/-- Map every arrow in a composable path. -/
def Path.map {a b : C.Obj} : Path C a b → Path D (F.obj a) (F.obj b)
  | .nil a => .nil (F.obj a)
  | .cons f hf p => .cons (f.map F) hf (map p)

@[simp] theorem Path.map_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).map F = (p.map F).append (s.map F) := by
  induction p <;> simp_all [Path.append, Path.map]

@[simp] theorem Path.map_length {a b : C.Obj} (p : Path C a b) : (p.map F).length = p.length := by
  induction p <;> simp_all [Path.length, Path.map]

@[simp] theorem Path.map_weight {a b : C.Obj} (p : Path C a b) : (p.map F).weight = p.weight := by
  induction p <;> simp_all [Path.weight, Path.map]

/-- Map the coefficient and all the bar letters without moving the base object. -/
def OpenWord.map {a b : C.Obj} (w : OpenWord C a b) : OpenWord D (F.obj a) (F.obj b) :=
  ⟨F.obj w.endObj, w.coeff.map F, w.path.map F⟩

/-- The induced map on based cyclic words. -/
def Word.map (w : Word C) : Word D := ⟨F.obj w.1, w.2.map F⟩

@[simp] theorem Word.map_degree (w : Word C) : (w.map F).degree = w.degree := by
  simp [Word.degree, Word.map, OpenWord.map, OpenWord.hdeg, OpenWord.weight]

@[simp] theorem Word.map_cyclic {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) :
    (cyclic C g p).map F = cyclic D (g.map F) (p.map F) := rfl

@[simp] theorem Word.map_barSlot {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    (barSlot C g p f hf s).map F = barSlot D (g.map F) (p.map F) (f.map F) hf (s.map F) := by
  simp [barSlot, Path.map]

/-- Reindex the formal generators along the functor. -/
def rawMap : Raw C →ₗ[k] Raw D := Finsupp.lmapDomain k k (Word.map F)

@[simp] theorem rawMap_single (w : Word C) (r : k) :
    rawMap F (Finsupp.single w r) = Finsupp.single (w.map F) r := Finsupp.mapDomain_single

/-- Each tensor relation maps to the corresponding relation on the image arrows. -/
theorem rawMap_relation {x : Raw C} (h : Relation C x) : Relation D (rawMap F x) := by
  cases h with
  | coeff_add f g h p =>
    simpa only [map_sub, map_add, rawMap_single, Word.map_cyclic, Arrow.map_add] using
      Relation.coeff_add (C := D) (f.map F) (g.map F) h (p.map F)
  | coeff_smul r f p =>
    simpa only [map_sub, map_smul, rawMap_single, Word.map_cyclic, Arrow.map_smul] using
      Relation.coeff_smul (C := D) r (f.map F) (p.map F)
  | bar_add g p f f' h hf hf' s =>
    have hslot := Word.map_barSlot F g p (f.add f' h) hf s
    simpa only [map_sub, map_add, rawMap_single, hslot, Word.map_barSlot, Arrow.map_add] using
      Relation.bar_add (C := D) (g.map F) (p.map F) (f.map F) (f'.map F) h hf hf' (s.map F)
  | bar_smul r g p f hf s =>
    have hslot := Word.map_barSlot F g p (f.smul r) hf s
    simpa only [map_sub, map_smul, rawMap_single, hslot, Word.map_barSlot, Arrow.map_smul] using
      Relation.bar_smul (C := D) r (g.map F) (p.map F) (f.map F) hf (s.map F)

/-- The induced linear map on the tensor quotient. -/
def mapChains : Chains C →ₗ[k] Chains D :=
  lift C ((relations D).mkQ.comp (rawMap F)) fun _ h => relation_zero D (rawMap_relation F h)

@[simp] theorem mapChains_tensor (w : Word C) :
    mapChains F (tensor C w) = tensor D (w.map F) := by
  change (relations D).mkQ (rawMap F (Finsupp.single w 1)) = _
  rw [rawMap_single]
  rfl

private theorem OpenWord.map_prepend_sum {a b c : C.Obj} (f : Arrow C b c)
    (hf : 0 < f.weight) (x : OpenWord C a c →₀ k) :
    Finsupp.lmapDomain k k (OpenWord.map F)
        (Finsupp.lmapDomain k k (OpenWord.prepend f hf) x) =
      Finsupp.lmapDomain k k (OpenWord.prepend (f.map F) hf)
        (Finsupp.lmapDomain k k (OpenWord.map F) x) := by
  simp only [← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp]
  rfl

/-- Transport commutes with the internal faces and the last face, in every length. -/
theorem OpenWord.map_tailBoundary {a c : C.Obj} (g : Arrow C c a) :
    ∀ {b : C.Obj} (p : Path C b c),
      (Finsupp.lmapDomain k k (OpenWord.map F)) (tailBoundary g p) =
        tailBoundary (g.map F) (p.map F)
  | _, .nil _ => map_zero _
  | _, .cons f _ (.nil _) => by
    simp [OpenWord.tailBoundary, Path.map, OpenWord.map, Finsupp.mapDomain_single]
  | _, .cons f hf (.cons f' hf' p) => by
    simp only [OpenWord.tailBoundary, Path.map, map_sub, Finsupp.coe_lmapDomain,
      Finsupp.mapDomain_single, OpenWord.map, Arrow.map_comp]
    have ht := (OpenWord.map_prepend_sum F f hf (tailBoundary g (.cons f' hf' p))).trans
      (congrArg (Finsupp.lmapDomain k k (OpenWord.prepend (f.map F) hf))
        (OpenWord.map_tailBoundary g (.cons f' hf' p)))
    simpa only [Finsupp.coe_lmapDomain, Path.map] using congrArg (fun x => _ - x) ht

private theorem map_at_base {a : C.Obj} (x : OpenWord C a a →₀ k) :
    rawMap F (Finsupp.lmapDomain k k (fun w : OpenWord C a a => (⟨a, w⟩ : Word C)) x) =
      Finsupp.lmapDomain k k (fun w : OpenWord D (F.obj a) (F.obj a) => ⟨F.obj a, w⟩)
        (Finsupp.lmapDomain k k (OpenWord.map F) x) := by
  simp only [rawMap, ← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp]
  rfl

/-- The cyclic first face and all other faces commute with the functor. -/
theorem Word.map_boundary (w : Word C) : rawMap F w.boundary = (w.map F).boundary := by
  obtain ⟨a, b, g, p⟩ := w
  cases p with
  | nil => exact map_zero _
  | cons f hf p =>
    simp only [Word.map, OpenWord.map, Path.map, Word.boundary, map_sub, rawMap_single,
      map_at_base, OpenWord.map_tailBoundary, Arrow.map_comp]

/-- The two composites agree already on formal linear combinations. -/
theorem rawMap_boundary : (rawMap F).comp (rawBoundary C) = (rawBoundary D).comp (rawMap F) := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, rawBoundary_single, rawMap_single, map_smul, Word.map_boundary]

/-- The induced map of positive cyclic cut complexes. -/
def mapHom : GComplex.Hom (complex C) (complex D) where
  f := mapChains F
  comm := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (relations C).mkQ_surjective x
    change (relations D).mkQ (rawMap F (rawBoundary C x)) =
      (relations D).mkQ (rawBoundary D (rawMap F x))
    exact congrArg (relations D).mkQ (LinearMap.congr_fun (rawMap_boundary F) x)
  deg_le h q := by
    refine degree_le (S := ((complex D).deg h q).comap (mapChains F)) fun w hw => ?_
    change mapChains F (tensor C w) ∈ degree D h q
    rw [mapChains_tensor]
    exact Submodule.mem_map_of_mem (Submodule.subset_span
      ⟨w.map F, (Word.map_degree F w).trans hw, rfl⟩)

section FunctorLaws

variable {E : DGCat k} (G : DGFunctor D E)

@[simp] theorem Arrow.map_id {a b : C.Obj} (f : Arrow C a b) : f.map (DGFunctor.id C) = f :=
  Arrow.ext rfl rfl

@[simp] theorem Path.map_id {a b : C.Obj} (p : Path C a b) : p.map (DGFunctor.id C) = p := by
  induction p <;> simp_all only [Path.map, Arrow.map_id] <;> rfl

@[simp] theorem Word.map_id (w : Word C) : w.map (DGFunctor.id C) = w := by
  obtain ⟨a, b, g, p⟩ := w
  change cyclic C (g.map (DGFunctor.id C)) (p.map (DGFunctor.id C)) = cyclic C g p
  rw [Arrow.map_id, Path.map_id]
  rfl

@[simp] theorem Arrow.map_map {a b : C.Obj} (f : Arrow C a b) :
    (f.map F).map G = f.map (F.comp G) := rfl

@[simp] theorem Path.map_map {a b : C.Obj} (p : Path C a b) :
    (p.map F).map G = p.map (F.comp G) := by
  induction p <;> simp_all [Path.map, DGFunctor.comp]

@[simp] theorem Word.map_map (w : Word C) : (w.map F).map G = w.map (F.comp G) := by
  obtain ⟨a, b, g, p⟩ := w
  simp [Word.map, OpenWord.map, DGFunctor.comp]

/-- Cyclic transport preserves identities on the whole tensor quotient. -/
theorem mapChains_id : mapChains (DGFunctor.id C) = LinearMap.id := by
  refine (relations C).linearMap_qext (Finsupp.lhom_ext fun w r => ?_)
  rw [← Finsupp.smul_single_one w r]
  simp only [map_smul, LinearMap.comp_apply]
  change r • mapChains (DGFunctor.id C) (tensor C w) = r • tensor C w
  rw [mapChains_tensor, Word.map_id]

/-- Cyclic transport respects composition on the whole tensor quotient. -/
theorem mapChains_comp : mapChains (F.comp G) = (mapChains G).comp (mapChains F) := by
  refine (relations C).linearMap_qext (Finsupp.lhom_ext fun w r => ?_)
  rw [← Finsupp.smul_single_one w r]
  simp only [map_smul, LinearMap.comp_apply]
  change r • mapChains (F.comp G) (tensor C w) = r • mapChains G (mapChains F (tensor C w))
  simp only [mapChains_tensor, Word.map_map]

/-- Inverse dg functors induce inverse maps on the cohomology of the cut. -/
theorem mapHom_quasiIso_of_inverse (G : DGFunctor D C)
    (hC : F.comp G = DGFunctor.id C) (hD : G.comp F = DGFunctor.id D) : (mapHom F).QuasiIso := by
  have hinv {M N : DGCat k} (U : DGFunctor M N) (V : DGFunctor N M)
      (h : U.comp V = DGFunctor.id M) : Function.LeftInverse (mapHom V).mapH (mapHom U).mapH := by
    intro x
    rw [← GComplex.Hom.mapH_comp]
    refine (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) (fun y => ?_) x).trans
      (GComplex.Hom.mapH_id _ x)
    change ((mapChains V).comp (mapChains U)) y = y
    rw [← mapChains_comp, h, mapChains_id]
    rfl
  exact ⟨(hinv F G hC).injective, (hinv G F hD).surjective⟩

end FunctorLaws

/-- The identity generator, including the empty-cut unit of X l.4342–4343, is preserved. -/
theorem Word.map_identityWord (a : C.Obj) :
    (identityWord C a).map F = identityWord D (F.obj a) := by
  have h : (identityArrow C a).map F = identityArrow D (F.obj a) :=
    Arrow.ext rfl (F.map_id a)
  change cyclic D ((identityArrow C a).map F) (.nil (F.obj a)) = _
  rw [h]
  rfl

namespace Unreduced

/-- Transport on the actual quotient by degenerate bar letters. -/
def mapRelativeHom : GComplex.Hom (relativeComplex C) (relativeComplex D) :=
  (relativeInsert D).comp ((mapHom F).comp (relativeProject C))

/-- Transport on the quotient agrees with transport on the positive presentation. -/
theorem mapRelativeHom_insert (x : (Hochschild.complex C).V) :
    (mapRelativeHom F).f ((relativeInsert C).f x) = (relativeInsert D).f ((mapHom F).f x) := by
  change (relativeInsert D).f ((mapHom F).f
    (((relativeProject C).f.comp (relativeInsert C).f) x)) = _
  rw [relativeProject_insert]
  rfl

/-- The quotient transports the positive chain-level quasi-isomorphism. -/
theorem mapRelativeHom_quasiIso (h : (mapHom F).QuasiIso) : (mapRelativeHom F).QuasiIso := by
  have hrel (M : DGCat k) := quasiIso_of_homotopyEquiv (relativeInsert M) (relativeProject M) 0
    (relativeProject_insert M) (by simp [relativeInsert_project])
  change Function.Bijective ((relativeInsert D).comp ((mapHom F).comp (relativeProject C))).mapH
  rw [Unreduced.mapH_comp, Unreduced.mapH_comp]
  exact (hrel D).1.comp (h.comp (hrel C).2)

end Unreduced

end ExoticS4.Hochschild
