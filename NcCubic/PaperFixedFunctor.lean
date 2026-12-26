/- Representability of the projective stabilizer on all complex algebras,
with a finite étale coordinate algebra. -/
module
public import NcCubic.PaperFixedGlobal

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial
variable {N : ℕ} (F : Equation N ℂ) (hN : 0 < N)

def gauge : Functional N := (exists_gauge F hN).choose

theorem gauge_ne : ∀ g ∈ stabilizer F, measure (gauge F hN) g.1.val ≠ 0 :=
  (exists_gauge F hN).choose_spec

abbrev RingOf := Slice.CoordinateRing F F (gauge F hN)

theorem finite : Module.Finite ℂ (RingOf F hN) := Slice.finite F F _
theorem etale : Algebra.Etale ℂ (RingOf F hN) := Slice.etale F F _

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def points (A : Type*) [CommRing A] [Algebra ℂ A] :
    (RingOf F hN →ₐ[ℂ] A) ≃ group (F.base (algebraMap ℂ A)) :=
  (Slice.pointsEquiv F F (gauge F hN)).trans (Equiv.ofBijective _
    (forget_bijective F _ (gauge_ne F hN) hN A))

theorem points_spec (x : RingOf F hN →ₐ[ℂ] A) :
    (points F hN A x).val = project (Slice.point F F (gauge F hN) x).val := rfl

theorem natural (x : RingOf F hN →ₐ[ℂ] A) (f : A →ₐ[ℂ] B) :
    (points F hN B (f.comp x)).val =
      Matrix.ProjGenLinGroup.map f.toRingHom (points F hN A x).val := by
  rw [points_spec,points_spec,Slice.point_comp]
  rfl

def complexPoints : (RingOf F hN →ₐ[ℂ] ℂ) ≃ group F :=
  (points F hN ℂ).trans (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro p
    rw [Slice.base_id]
    rfl))

theorem complexPoints_val (x : RingOf F hN →ₐ[ℂ] ℂ) :
    (complexPoints F hN x).val = (points F hN ℂ x).val := rfl

def split : RingOf F hN ≃ₐ[ℂ] (group F → ℂ) :=
  have := etale F hN
  (Slice.split F F (gauge F hN)).trans
    (AlgEquiv.piCongrLeft ℂ (fun _ => ℂ)
      ((Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum ℂ (RingOf F hN)).symm.trans
        (complexPoints F hN)))

theorem split_apply (x : RingOf F hN) (g : group F) :
    split F hN x g = (complexPoints F hN).symm g x := by
  have := etale F hN
  let y := (complexPoints F hN).symm g
  let p : PrimeSpectrum ℂ := ⟨⊥,inferInstance⟩
  have h := Algebra.FormallyEtale.equivPiOfIsSepClosed_comap y x p
  rw [Algebra.FormallyEtale.equivPiOfIsSepClosed_self_apply] at h
  have he : p.comap y = Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum ℂ (RingOf F hN) y := by
    apply PrimeSpectrum.ext
    rfl
  rw [he] at h
  rw [split,AlgEquiv.trans_apply,AlgEquiv.piCongrLeft_apply,
    Equiv.piCongrLeft_apply_eq_cast,cast_eq]
  exact h

def constant (A : Type*) [CommRing A] [Algebra ℂ A] :
    ((group F → ℂ) →ₐ[ℂ] A) ≃ group (F.base (algebraMap ℂ A)) :=
  (AlgEquiv.arrowCongr (split F hN) (AlgEquiv.refl : A ≃ₐ[ℂ] A)).symm.trans
    (points F hN A)

theorem constant_comp (x : (group F → ℂ) →ₐ[ℂ] A) (f : A →ₐ[ℂ] B) :
    (constant F hN B (f.comp x)).val =
      Matrix.ProjGenLinGroup.map f.toRingHom (constant F hN A x).val :=
  natural F hN (x.comp (split F hN).toAlgHom) f

theorem constant_eval (g : group F) :
    (constant F hN ℂ (Pi.evalAlgHom ℂ (fun _ => ℂ) g)).val = g.val := by
  have he : (Pi.evalAlgHom ℂ (fun _ => ℂ) g).comp (split F hN).toAlgHom =
      (complexPoints F hN).symm g := AlgHom.ext fun x => split_apply F hN x g
  change (complexPoints F hN ((Pi.evalAlgHom ℂ (fun _ => ℂ) g).comp
    (split F hN).toAlgHom)).val = _
  rw [he,Equiv.apply_symm_apply]

end NcCubic.Paper.ProjectiveAut
