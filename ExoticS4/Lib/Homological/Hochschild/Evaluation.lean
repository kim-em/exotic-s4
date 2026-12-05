module

public import ExoticS4.Lib.Homological.Hochschild.Complex
public import ExoticS4.Lib.Homological.Cohomology

/-!
# Maps from positive cyclic Hochschild chains

The algebraic part of the disk-insertion acceptance test, F l.2591–2595.
An evaluation on formal cyclic words which is multilinear, homogeneous and satisfies
the cyclic boundary equation induces an actual chain map on the tensor quotient.
Its value on the identity class is its specified length-zero value.

The source is the existing positive cyclic complex of homological-degree-zero,
nonnegative quantum arrows. This does not construct the Hochschild coend of an
enhanced dg disk category, nor the geometric balanced insertion. Higher word values
are allowed here; no assumption that positive-length insertions vanish is made.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k} {V : GComplex k}

/-- Finite cyclic components of an insertion, before imposing tensor relations.
The boundary equation is checked on actual words with the categorical cyclic faces,
not assumed as a map on the quotient or on cohomology. -/
structure Evaluation (C : DGCat k) (V : GComplex k) where
  /-- Linear extension of the word values. Every input is a finite sum. -/
  raw : Raw C →ₗ[k] V.V
  /-- Multilinearity in the coefficient and every bar slot. -/
  multilinear : ∀ x, Relation C x → raw x = 0
  /-- The value on a word has its shifted homological and quantum degrees. -/
  homogeneous : ∀ w : Word C, raw (Finsupp.single w 1) ∈ V.deg w.degree.1 w.degree.2
  /-- The finite cyclic component equation, including every higher word value. -/
  equation : ∀ w : Word C, raw w.boundary = V.d (raw (Finsupp.single w 1))

namespace Evaluation

variable (E : Evaluation C V)

/-- Descend the word components through actual tensor multilinearity. -/
def linearMap : Chains C →ₗ[k] V.V := lift C E.raw E.multilinear

@[simp] theorem linearMap_mkQ (x : Raw C) :
    E.linearMap (Submodule.Quotient.mk x) = E.raw x := rfl

@[simp] theorem linearMap_tensor (w : Word C) :
    E.linearMap (tensor C w) = E.raw (Finsupp.single w 1) := rfl

theorem comm_tensor (w : Word C) :
    E.linearMap (boundary C (tensor C w)) = V.d (E.linearMap (tensor C w)) := by
  simpa only [boundary_tensor, boundaryEval, Submodule.mkQ_apply, linearMap_mkQ,
    linearMap_tensor] using E.equation w

theorem comm (x : Chains C) : E.linearMap (boundary C x) = V.d (E.linearMap x) := by
  exact mem_of_tensors
    (LinearMap.eqLocus (E.linearMap ∘ₗ boundary C) (V.d ∘ₗ E.linearMap))
    E.comm_tensor x

/-- The disk word components induce an actual map out of Hochschild chains. -/
def chainMap : GComplex.Hom (complex C) V where
  f := E.linearMap
  comm := LinearMap.ext E.comm
  deg_le h q _ hx := degree_le (S := (V.deg h q).comap E.linearMap)
    (fun w hw => by
      simpa only [Submodule.mem_comap, linearMap_tensor, hw] using E.homogeneous w) hx

/-- Every actual chain map has cyclic components. Together with `chainMap`, this
shows that no component or quotient condition was lost in the construction. -/
def ofHom (φ : GComplex.Hom (complex C) V) : Evaluation C V where
  raw := φ.f ∘ₗ (relations C).mkQ
  multilinear _ hx := (congrArg φ.f (relation_zero C hx)).trans (map_zero φ.f)
  homogeneous w := φ.deg_le _ _ (tensor_mem_degree w)
  equation w := (congrArg φ.f (boundary_tensor w)).symm.trans (φ.comm_apply (tensor C w))

@[simp] theorem ofHom_chainMap_f (φ : GComplex.Hom (complex C) V) :
    (ofHom φ).chainMap.f = φ.f :=
  LinearMap.ext ((relations C).mkQ_surjective.forall.2 fun _ => rfl)

/-- An exterior chain map transports every cyclic component, including the higher
ones. This applies in particular when the target is a coherent direct-sum bar. -/
def postcompose {W : GComplex k} (φ : GComplex.Hom V W) : Evaluation C W where
  raw := φ.f ∘ₗ E.raw
  multilinear _ hx := (congrArg φ.f (E.multilinear _ hx)).trans (map_zero φ.f)
  homogeneous w := φ.deg_le _ _ (E.homogeneous w)
  equation w := (congrArg φ.f (E.equation w)).trans (φ.comm_apply _)

theorem postcompose_chainMap_f {W : GComplex k} (φ : GComplex.Hom V W) :
    (E.postcompose φ).chainMap.f = φ.f ∘ₗ E.chainMap.f :=
  LinearMap.ext ((relations C).mkQ_surjective.forall.2 fun _ => rfl)

/-- The transported insertion agrees on cohomology with exterior composition. -/
theorem postcompose_mapH {W : GComplex k} (φ : GComplex.Hom V W) (ξ : (complex C).H) :
    (E.postcompose φ).chainMap.mapH ξ = φ.mapH (E.chainMap.mapH ξ) :=
  (GComplex.Hom.mapH_congr (fun x => LinearMap.congr_fun
    (E.postcompose_chainMap_f φ) x) ξ).trans (GComplex.Hom.mapH_comp φ E.chainMap ξ)

end Evaluation

/-- The homogeneous identity arrow of an object. -/
def identityArrow (C : DGCat k) (a : C.Obj) : Arrow C a a :=
  ⟨0, C.id a, C.id_deg a⟩

/-- The length-zero identity word, retaining its disk object. -/
def identityWord (C : DGCat k) (a : C.Obj) : Word C :=
  cyclic C (identityArrow C a) (.nil a)

/-- The identity word is a cocycle in the actual tensor quotient. -/
theorem identity_closed (C : DGCat k) (a : C.Obj) :
    (complex C).d (tensor C (identityWord C a)) = 0 := by
  exact (boundary_tensor (identityWord C a)).trans (map_zero (relations C).mkQ)

/-- The Hochschild identity class of the named disk object. -/
def identityClass (C : DGCat k) (a : C.Obj) : (complex C).H :=
  (complex C).cls (tensor C (identityWord C a)) (identity_closed C a)

/-- The prescribed insertion is closed as a consequence of the component equations. -/
theorem Evaluation.identity_value_closed (E : Evaluation C V) (a : C.Obj) :
    V.d (E.raw (Finsupp.single (identityWord C a) 1)) = 0 :=
  E.chainMap.map_closed (identity_closed C a)

/-- F l.2591–2595, algebraic identity-class acceptance: the induced Hochschild map
takes the identity class to the specified length-zero component. -/
theorem Evaluation.mapH_identityClass (E : Evaluation C V) (a : C.Obj) :
    E.chainMap.mapH (identityClass C a) =
      V.cls (E.raw (Finsupp.single (identityWord C a) 1)) (E.identity_value_closed a) := rfl

/-- The marking contract for an independently prescribed insertion: identifying
its actual length-zero word value suffices, without assuming the desired map on H. -/
theorem Evaluation.mapH_identityClass_of_marking (E : Evaluation C V) (a : C.Obj)
    (insertion : V.V) (hi : V.d insertion = 0)
    (hmark : E.raw (Finsupp.single (identityWord C a) 1) = insertion) :
    E.chainMap.mapH (identityClass C a) = V.cls insertion hi :=
  (E.mapH_identityClass a).trans (V.cls_congr (E.identity_value_closed a) hi hmark)

end ExoticS4.Hochschild
