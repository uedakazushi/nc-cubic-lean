/- Identification of the descended action on arbitrary local test
algebras. The equivariance formula uses GL modulo scalars on a
trivializing open and hence computes the action on local tensors. -/
module
public import NcCubic.PaperRelativePGLSquare

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Framing
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V T : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
  (D : Framing a p) [IsAffine T.left]

theorem act_iff (m : T ⟶ object N) (x y : T ⟶ U) :
    D.action.act m (x ≫ p) = y ≫ p ↔ Arrow (value N T m) (D.read T x) (D.read T y) := by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := D.full _ _ _ h
    rw [← hg,project_comp]
    exact arrow_of_carries ((D.equivariant T g x y).mp he)
  · intro h
    obtain ⟨g,hg,he⟩ := arrow_lifts h
    let k := (RelativeGroup.value N T).symm g
    have hk : k ≫ project N = m := by
      apply (value N T).injective
      rw [project_comp,show RelativeGroup.value N T k = g from MulEquiv.apply_symm_apply _ _,hg]
    have he' : a.act k x = y := (D.equivariant T k x y).mpr (by
      rw [show RelativeGroup.value N T k = g from MulEquiv.apply_symm_apply _ _]
      exact he)
    rw [← hk]
    exact (D.equiv k x).trans (congrArg (· ≫ p) he')

variable [IsLocalRing (Global T)]

def localObject (x : T ⟶ V) : LocalTotal N (Global T) :=
  localClass (D.read T (D.splits.lift x).choose)

theorem localObject_apply (x : T ⟶ U) :
    D.localObject (x ≫ p) = localClass (D.read T x) :=
  (D.class_eq _ _).mp (D.splits.lift _).choose_spec

theorem localObject_injective : Function.Injective (D.localObject (T := T)) := by
  intro x y h
  obtain ⟨u,rfl⟩ := D.splits.lift x
  obtain ⟨v,rfl⟩ := D.splits.lift y
  rw [D.localObject_apply,D.localObject_apply] at h
  exact (D.class_eq _ _).mpr h

theorem localObject_action (m : T ⟶ object N) (y : T ⟶ V) :
    D.localObject (D.action.act m y) =
      (localEquiv N (Global T)).symm (value N T m) • D.localObject y := by
  obtain ⟨g,rfl⟩ := (project_splits N).lift m
  obtain ⟨x,rfl⟩ := D.splits.lift y
  change D.localObject (D.act _ _) = _
  rw [D.equiv,D.localObject_apply,D.localObject_apply,D.class_act]

end NcCubic.Paper.RelativePGL.Framing

namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] (hN : 0 < N)
  {T D : Over Base} [IsAffine T.left] [IsLocalRing (Global T)]

/-- The local representatives of the scheme of pairs satisfy the Jacobi equations,
including over nonreduced local test algebras. -/
theorem local_jacobi (x : T ⟶ Pairs N) :
    ideal ((pairFraming hN).localObject x) = ⊥ := by
  obtain ⟨u,rfl⟩ := (pairFraming hN).splits.lift x
  rw [Framing.localObject_apply,ideal_zero_iff]
  exact (readPair hN u).property

theorem local_exists (x : LocalTotal N (Global T)) (hx : ideal x = ⊥) :
    ∃ y : T ⟶ Pairs N, (pairFraming hN).localObject y = x := by
  induction x using Quotient.inductionOn with
  | _ u =>
    obtain ⟨v,hv⟩ := (readPair_bijective hN T).surjective ⟨u,(ideal_zero_iff u).mp hx⟩
    refine ⟨v ≫ pairMap hN,?_⟩
    rw [Framing.localObject_apply]
    exact congrArg localClass (congrArg Subtype.val hv)

def localPairs : (T ⟶ Pairs N) ≃ {x : LocalTotal N (Global T) // ideal x = ⊥} :=
  Equiv.ofBijective (fun y => ⟨(pairFraming hN).localObject y,local_jacobi hN y⟩)
    ⟨fun _ _ e => (pairFraming hN).localObject_injective (congrArg Subtype.val e),
      fun x => (local_exists hN x.val x.property).imp fun _ h => Subtype.ext h⟩

theorem localPairs_action (g : T ⟶ object N) (x : T ⟶ Pairs N) :
    (localPairs hN ((projectivePairAction hN).act g x)).val =
      (localEquiv N (Global T)).symm (value N T g) • (localPairs hN x).val :=
  (pairFraming hN).localObject_action g x

theorem localPairs_natural [IsAffine D.left] [IsLocalRing (Global D)]
    (f : D ⟶ T) (x : T ⟶ Pairs N) :
    (localPairs hN (f ≫ x)).val = LocalTotal.base (pull f).toRingHom (localPairs hN x).val := by
  obtain ⟨u,rfl⟩ := (pairFraming hN).splits.lift x
  change (pairFraming hN).localObject _ = LocalTotal.base _ ((pairFraming hN).localObject _)
  rw [← Category.assoc,Framing.localObject_apply,Framing.localObject_apply]
  exact congrArg localClass (readPair_natural hN f u)

end NcCubic.Paper.RelativePGL
