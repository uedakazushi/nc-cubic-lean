/- Equations of the closed image of the original degeneracy scheme.
On each ambient chart they are the equations of the original scheme
together with the alternating products of the lifted coordinate brackets. -/
module
public import NcCubic.PaperBondalPower

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal
open AlgebraicGeometry CategoryTheory Geometry MvPolynomial

variable {Z S Y : Scheme} {g : Z ⟶ S} (r : Z ⟶ Y) [IsClosedImmersion r]
    (π : AlgebraicBivector g) (j : ℕ) (U : Y.affineOpens) (J : Ideal Γ(Y,U.1))
    {σ : Type*} (q : MvPolynomial σ ℂ →+* Γ(Y,U.1)) (hq : Function.Surjective q)
    (hc : ∀ (c : ℂ) (t : Γ(Z,r ⁻¹ᵁ U.1)),
      (algebraicBivectorBracket g π).bracket _ ((r.app U.1).hom (q (C c))) t = 0)
    (p : σ → σ → Γ(Y,U.1))
    (hp : ∀ i l, (algebraicBivectorBracket g π).bracket _
      ((r.app U.1).hom (q (X i))) ((r.app U.1).hom (q (X l))) = (r.app U.1).hom (p i l))

include hq hc hp

theorem power_image_eq :
    ((powerIdeal π j).subschemeι ≫ r).ker.ideal U =
      r.ker.ideal U ⊔ Ideal.span (Set.range fun v : Fin (j+1) × Bool → σ =>
        ∑ τ : Equiv.Perm (Fin (j+1) × Bool), (Equiv.Perm.sign τ : ℤ) •
          ∏ i, p (v (τ (i,false))) (v (τ (i,true)))) := by
  let V : Z.affineOpens := ⟨_,U.2.preimage r⟩
  let a := (r.app U.1).hom
  have ha : Function.Surjective a := r.app_surjective U.1 U.2
  have hker : ((powerIdeal π j).subschemeι ≫ r).ker.ideal U =
      Ideal.comap a ((powerIdeal π j).subschemeι.ker.ideal V) := by
    rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply]
    rfl
  let A (v : Fin (j+1) × Bool → σ) :=
    ∑ τ : Equiv.Perm (Fin (j+1) × Bool), (Equiv.Perm.sign τ : ℤ) •
      ∏ i, p (v (τ (i,false))) (v (τ (i,true)))
  have hA : Ideal.span (Set.range (power π j V.1)) = (Ideal.span (Set.range A)).map a := by
    rw [power_span_X π j V.1 (a.comp q) (ha.comp hq) hc,Ideal.map_span,← Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext v
    simp only [power,A,a,V,Function.comp_apply,RingHom.comp_apply,map_sum,map_zsmul,map_prod,hp]
  rw [hker,Scheme.IdealSheafData.ker_subschemeι,powerIdeal_ideal,hA,
    Ideal.comap_map_of_surjective' a ha,Scheme.Hom.ker_apply,sup_comm]

/-- The test is over an arbitrary quotient, retaining all nilpotents. -/
theorem power_image_le :
    ((powerIdeal π j).subschemeι ≫ r).ker.ideal U ≤ J ↔ r.ker.ideal U ≤ J ∧
      ∀ v : Fin (j+1) × Bool → σ,
        (∑ τ : Equiv.Perm (Fin (j+1) × Bool), (Equiv.Perm.sign τ : ℤ) •
          ∏ i, Ideal.Quotient.mk J (p (v (τ (i,false))) (v (τ (i,true))))) = 0 := by
  rw [power_image_eq r π j U q hq hc p hp,sup_le_iff,Ideal.span_le,Set.range_subset_iff]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  rw [SetLike.mem_coe,← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sum,map_zsmul,map_prod]

end NcCubic.Paper.Bondal
