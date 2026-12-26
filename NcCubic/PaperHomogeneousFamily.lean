/- A family of algebraic automorphisms, natural on every affine test
scheme. Any arc in the parameter scheme gives a motion at the identity
after translation by the inverse of its special value. -/
module
public import NcCubic.PaperToricArc

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
open AlgebraicGeometry CategoryTheory Infinitesimal
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

structure Family (g : Y ⟶ Spec (CommRingCat.of ℂ)) (f : X ⟶ Spec (CommRingCat.of ℂ)) where
  act : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Point g R → (Point f R ≃ Point f R)
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (t : Point g R) (p : Point f R) (e : R →ₐ[ℂ] S),
      (act t p).map e = act (t.map e) (p.map e)

namespace Family
variable (F : Family g f)

theorem inverse_natural (t : Point g R) (p : Point f R) (e : R →ₐ[ℂ] S) :
    ((F.act t).symm p).map e = (F.act (t.map e)).symm (p.map e) := by
  apply (F.act (t.map e)).injective
  rw [← F.natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def orbit (x : Point f ℂ) (t : Point g R) : Point f R :=
  F.act t (x.map (Algebra.ofId ℂ R))

theorem orbit_map (x : Point f ℂ) (t : Point g R) (e : R →ₐ[ℂ] S) :
    (F.orbit x t).map e = F.orbit x (t.map e) := by
  rw [orbit,F.natural,Point.map_map,Algebra.comp_ofId,orbit]

def Transitive (x : Point f ℂ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K] (p : Point f K),
    ∃ t : Point g K, F.orbit x t = p

theorem dualMap_reduce (R : Type) [CommRing R] [Algebra ℂ R] :
    (reduce R).comp (dualMap (Algebra.ofId ℂ R)) =
      (Algebra.ofId ℂ R).comp (reduce ℂ) := by
  apply AlgHom.ext
  intro x
  rfl

theorem dualMap_natural (e : R →ₐ[ℂ] S) :
    (dualMap e).comp (dualMap (Algebra.ofId ℂ R)) = dualMap (Algebra.ofId ℂ S) := by
  apply AlgHom.ext
  intro x
  exact TrivSqZeroExt.ext (e.commutes x.fst) (e.commutes x.snd)

def motion (t : Point g (DualNumber ℂ)) : Motion f where
  move {R} _ _ p :=
    F.act (t.map (dualMap (Algebra.ofId ℂ R)))
      (((F.act ((t.map (reduce ℂ)).map (Algebra.ofId ℂ R))).symm p).map (extend R))
  zero {R} _ _ p := by
    rw [F.natural,Point.map_map,dualMap_reduce,← Point.map_map,Point.map_map _
      (extend R) (reduce R),reduce_extend,Point.map_id,Equiv.apply_symm_apply]
  natural {R S} _ _ _ _ p e := by
    rw [F.natural,Point.map_map,dualMap_natural,Point.map_map _ (extend R),
      dualMap_comp,← Point.map_map _ e (extend S),F.inverse_natural,Point.map_map _
        (Algebra.ofId ℂ R) e,Algebra.comp_ofId]

theorem motion_orbit (x : Point f ℂ) (t : Point g (DualNumber ℂ)) :
    (F.motion t).move (F.orbit x (t.map (reduce ℂ))) = F.orbit x t := by
  have h : dualMap (Algebra.ofId ℂ ℂ) = AlgHom.id ℂ (DualNumber ℂ) := by
    apply AlgHom.ext
    intro y
    rfl
  simp only [motion,orbit,h,Point.map_id]
  simp only [Algebra.ofId_self,Point.map_id,Equiv.symm_apply_apply]
  rfl

end Family
end NcCubic.Paper.Homogeneous
