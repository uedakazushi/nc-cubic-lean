/- Polynomial tensor products and determinant expressions. These
lemmas concern restrictions to the actual tangent spaces, so no
independence of ambient coordinate differentials is required. -/
module

public import NcCubic.PaperVanishingTensor

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial Matrix
variable {r n p : ℕ} (Z : Variety r n)

theorem prod_mem (F : Fin p → Idx r → S r) :
    (fun u : Z.Args p => ∏ j, ∑ k, eval u.x.coord (F j k) * u.v j k) ∈ Z.tensors p := by
  refine ⟨fun I => ∏ j, F j (I j),?_⟩
  ext u
  simp [expansion,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem det_mem (F : Fin p → Fin p → Idx r → S r) :
    (fun u : Z.Args p =>
      (Matrix.of fun i j => ∑ k, eval u.x.coord (F i j k) * u.v j k).det) ∈ Z.tensors p := by
  let G (σ : Equiv.Perm (Fin p)) : Z.Value p :=
    fun u => ∏ j, ∑ k, eval u.x.coord (F (σ j) j k) * u.v j k
  have h : ∑ σ, (C (Equiv.Perm.sign σ : ℂ) : S r) • G σ ∈ Z.tensors p :=
    Submodule.sum_mem _ (fun σ _ => Submodule.smul_mem _ _
      (Z.prod_mem (fun j => F (σ j) j)))
  convert h using 1
  ext u
  simp [G,Finset.sum_apply,smul_value,Matrix.det_apply']

def numerator (a : Idx r) (I : Fin p → Idx r) : Z.Value p := fun u =>
  (Matrix.of fun i j => u.x.coord a * u.v j (I i) - u.x.coord (I i) * u.v j a).det

theorem numerator_mem (a : Idx r) (I : Fin p → Idx r) : Z.numerator a I ∈ Z.tensors p := by
  let F (i _j : Fin p) (k : Idx r) : S r :=
    (if k = I i then X a else 0) - (if k = a then X (I i) else 0)
  convert Z.det_mem F using 1
  funext u
  apply congrArg Matrix.det
  ext i j
  simp only [F,Matrix.of_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (I i)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk
      simp [hk]
    · simp

end NcCubic.Paper.LowTwist.Variety
