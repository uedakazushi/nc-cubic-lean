/- The sheaf of coordinate tuples proportional to every representative
over the base ring. Its defining equations are linear and local. -/
module
public import NcCubic.PolarTuple
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Descent
public import StacksFrontier.AlgebraicGeometry.SheafDescent.Basic
public import Mathlib.CategoryTheory.Sites.Spaces

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory Opposite
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {A ι : Type} [CommRing A] {X : Scheme.{0}} (t : A →+* Γ(X,⊤))

def scalar (U : X.Opens) : A →+* Γ(X,U) :=
  (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp t

theorem scalar_top : scalar t ⊤ = t := by
  apply RingHom.ext
  intro x
  change X.presheaf.map (𝟙 (op ⊤)) (t x) = t x
  rw [X.presheaf.map_id]
  rfl

theorem scalar_map {U V : X.Opens} (f : V ⟶ U) (a : A) :
    X.presheaf.map f.op (scalar t U a) = scalar t V a := by
  change X.presheaf.map f.op (X.presheaf.map (homOfLE le_top).op (t a)) = _
  rw [← X.presheaf.map_comp_apply]
  rfl

variable (p : ι → A)

def tuples (U : X.Opens) : Submodule Γ(X,U) (ι → Γ(X,U)) where
  carrier := {v | ∀ q : ι → A, Parallel p q → Parallel (scalar t U ∘ q) v}
  add_mem' {v w} hv hw q hq i j := by
    simp only [Pi.add_apply]
    rw [mul_add,add_mul,hv q hq i j,hw q hq i j]
  zero_mem' q hq i j := by simp
  smul_mem' a v hv q hq := (hv q hq).smul a

def restrict {U V : X.Opens} (f : V ⟶ U) : tuples t p U →+ tuples t p V where
  toFun v := ⟨(X.presheaf.map f.op).hom ∘ v.val,by
    intro q hq
    have h := (v.property q hq).map (X.presheaf.map f.op).hom
    have he : (X.presheaf.map f.op).hom ∘ scalar t U ∘ q = scalar t V ∘ q :=
      funext (fun i => scalar_map t f (q i))
    rwa [he] at h⟩
  map_zero' := Subtype.ext (funext (fun _ => map_zero _))
  map_add' _ _ := Subtype.ext (funext (fun _ => map_add _ _ _))

def presheaf : TopCat.Presheaf AddCommGrpCat.{0} X where
  obj U := AddCommGrpCat.of (tuples t p U.unop)
  map f := AddCommGrpCat.ofHom (restrict t p f.unop)
  map_id U := by
    ext v i
    change X.presheaf.map (𝟙 U) ((v : tuples t p U.unop).val i) = _
    rw [X.presheaf.map_id]
    rfl
  map_comp {U V W} f g := by
    ext v i
    exact X.presheaf.map_comp_apply f g ((v : tuples t p U.unop).val i)

instance presheafModule (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) ((presheaf t p).obj U) :=
  inferInstanceAs (Module Γ(X,U.unop) (tuples t p U.unop))

theorem presheaf_smul ⦃U V : X.Opensᵒᵖ⦄ (f : U ⟶ V) (r : X.ringCatSheaf.obj.obj U)
    (s : (presheaf t p).obj U) :
    (presheaf t p).map f (r • s) = X.ringCatSheaf.obj.map f r • (presheaf t p).map f s := by
  apply Subtype.ext
  funext i
  exact map_mul (X.presheaf.map f).hom r ((s : tuples t p U.unop).val i)

theorem sheaf_condition : (presheaf t p).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ U s hs
  let z (k : κ) : tuples t p (U k) := s k
  choose v hv hu using fun i : ι => X.sheaf.existsUnique_gluing U
    (fun k => (z k).val i) (fun k l =>
      congrArg (fun a : tuples t p (U k ⊓ U l) => a.val i) (hs k l))
  have hm : v ∈ tuples t p (iSup U) := by
    intro q hq i j
    apply X.sheaf.eq_of_locally_eq U
    intro k
    simp only [Function.comp_apply,map_mul,hv i k,hv j k]
    change X.presheaf.map (TopologicalSpace.Opens.leSupr U k).op (scalar t (iSup U) (q i)) * _ =
      _ * X.presheaf.map (TopologicalSpace.Opens.leSupr U k).op (scalar t (iSup U) (q j))
    rw [scalar_map,scalar_map]
    exact (z k).property q hq i j
  refine ⟨⟨v,hm⟩,fun k => Subtype.ext (funext fun i => hv i k),fun w hw => ?_⟩
  apply Subtype.ext
  funext i
  exact hu i _ (fun k => congrArg (fun a : tuples t p (U k) => a.val i) (hw k))

def sheaf : X.Modules :=
  ⟨PresheafOfModules.ofPresheaf (presheaf t p) (presheaf_smul t p),sheaf_condition t p⟩

end NcCubic.Paper.Polar
