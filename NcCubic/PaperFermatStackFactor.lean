/- The projective monomial action has exactly the common diagonal
scalars as kernel. -/
module
public import NcCubic.PaperFermatStackMatrix

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open Family ProjectiveAut
variable {N : ℕ}

theorem scalar_right (g : GLN N ℂ) (u : ℂˣ) (i j : Fin N) :
    (g * scalar N u).val i j = g.val i j * (u : ℂ) := by
  simp [Units.val_mul,Matrix.mul_apply,Matrix.diagonal_apply]

variable {z w : Diagonal N} {σ τ : Perm N}

theorem normalized_eq (hN : 0 < N) :
    normalized z σ = normalized w τ ↔ element z σ = element w τ := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (project_eq _ hN (preserves z σ) (preserves w τ)).mp
      (congrArg Subtype.val h)
    have hroot : u ^ 3 = 1 := by
      have hs := congrArg Prod.snd hu
      change (1 : ℂˣ) * u ^ 3 = 1 at hs
      rwa [one_mul] at hs
    have hem (i j : Fin N) : matrix z σ i j * (u : ℂ) = matrix w τ i j :=
      (scalar_right (linear z σ) u i j).symm.trans
        (congrArg (fun g : Change N ℂ => g.1.val i j) hu)
    have he : σ = τ := by
      ext1 j
      apply (matrix_ne w τ _ _).mp
      rw [← hem]
      exact mul_ne_zero ((matrix_ne z σ _ _).mpr rfl) u.ne_zero
    subst τ
    let ξ : μ₃ := ⟨u,(mem_rootsOfUnity _ _).mpr hroot⟩
    have hw : z * (fun _ => ξ) = w := by
      funext i
      refine Subtype.ext (Units.ext ?_)
      have hv := hem i (σ.symm i)
      simp only [matrix_apply,Equiv.apply_symm_apply,ite_true] at hv
      exact hv
    rw [← hw]
    apply congrArg (fun x => SemidirectProduct.mk (φ := permute N) x σ)
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact ⟨ξ,rfl⟩
  · intro h
    have he : σ = τ := congrArg SemidirectProduct.right h
    subst τ
    have he' : (QuotientGroup.mk z : ProjectiveDiagonal N) = QuotientGroup.mk w :=
      congrArg SemidirectProduct.left h
    obtain ⟨ξ,hξ⟩ := QuotientGroup.eq.mp he'
    have hw : w = z * (fun _ => ξ) := by rw [← hξ,mul_inv_cancel_left]
    subst w
    apply Subtype.ext
    apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨ξ.val,Units.ext ?_⟩
    ext i j
    rw [scalar_right]
    change matrix z σ i j * value ξ = matrix (z * (fun _ => ξ)) σ i j
    rw [matrix_apply,matrix_apply,ite_mul,zero_mul]
    rfl

def monomialMap (hN : 0 < N) : Monomial N →* Aut N where
  toFun p := normalized p.left.out p.right
  map_one' := by
    have he : element ((1 : ProjectiveDiagonal N).out) 1 = element (1 : Diagonal N) 1 :=
      congrArg (fun z => (⟨z,1⟩ : Monomial N)) (Quotient.out_eq _)
    refine ((normalized_eq hN).mpr he).trans ?_
    apply Subtype.ext
    have h : linear (1 : Diagonal N) 1 = 1 := Units.ext matrix_one
    change Matrix.ProjGenLinGroup.mk (linear (1 : Diagonal N) 1) = 1
    rw [h,map_one]
  map_mul' p q := by
    rw [normalized_mul,normalized_eq hN,← element_mul]
    have hh (x : Monomial N) : element x.left.out x.right = x := by
      rcases x with ⟨a,b⟩
      exact congrArg (fun z => (⟨z,b⟩ : Monomial N)) (Quotient.out_eq _)
    rw [hh,hh,hh]

theorem monomialMap_element (hN : 0 < N) (z : Diagonal N) (σ : Perm N) :
    monomialMap hN (element z σ) = normalized z σ :=
  (normalized_eq hN).mpr (congrArg (fun x => (⟨x,σ⟩ : Monomial N)) (Quotient.out_eq _))

theorem monomialMap_injective (hN : 0 < N) : Function.Injective (monomialMap hN) := by
  intro p q
  obtain ⟨z,σ,rfl⟩ := element_surjective p
  obtain ⟨w,τ,rfl⟩ := element_surjective q
  rw [monomialMap_element,monomialMap_element]
  exact (normalized_eq hN).mp

end NcCubic.Paper.Fermat.Symmetry
