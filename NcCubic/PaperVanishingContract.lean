/- Prepending a covector to a polynomial tensor. The quotient map is
surjective by splitting off the first index of each monomial. -/
module

public import NcCubic.PaperVanishingTensor

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
variable {r n p : ℕ} {Z : Variety r n}

def Args.tail (a : Z.Args (p+1)) : Z.Args p :=
  ⟨a.x,fun j => a.v j.succ,fun j => a.mem j.succ⟩

def Args.cons (a : Z.Args p) (v : Vec r) (hv : v ∈ tangent a.x) : Z.Args (p+1) :=
  ⟨a.x, Fin.cons v a.v, by
    intro j
    cases j using Fin.cases with
    | zero => exact hv
    | succ k => simpa using a.mem k⟩

@[simp] theorem Args.tail_cons (a : Z.Args p) (v : Vec r) (hv : v ∈ tangent a.x) :
    (a.cons v hv).tail = a := by
  simp [tail,cons]

variable (Z)

def prepend (p : ℕ) : (Idx r → Z.tensors p) →ₗ[S r] Z.Value (p+1) where
  toFun h a := ∑ j, (h j).val a.tail * a.v 0 j
  map_add' _ _ := by
    ext a
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext a
    simp [smul_value,mul_assoc,Finset.mul_sum,Args.tail]

theorem prepend_expansion (c : (Fin (p+1) → Idx r) → S r) (h : Idx r → Z.tensors p)
    (hc : ∀ j, (h j).val = Z.expansion p (fun I => c (Fin.cons j I))) :
    Z.prepend p h = Z.expansion (p+1) c := by
  ext a
  rw [show Z.prepend p h a = ∑ j, (h j).val a.tail * a.v 0 j from rfl]
  simp_rw [hc]
  let e := Fin.consEquiv (n := p) fun _ => Idx r
  change ∑ j, (∑ I, eval a.x.coord (c (Fin.cons j I)) * ∏ i, a.v i.succ (I i)) * a.v 0 j =
    ∑ I, eval a.x.coord (c I) * ∏ i, a.v i (I i)
  rw [← e.sum_comp (fun I => eval a.x.coord (c I) * ∏ i, a.v i (I i)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I _
  change _ = eval a.x.coord (c (Fin.cons j I)) * ∏ i, a.v i ((Fin.cons j I : Fin (p+1) → Idx r) i)
  simp [Fin.prod_univ_succ,mul_assoc,mul_comm]

theorem prepend_mem (h : Idx r → Z.tensors p) : Z.prepend p h ∈ Z.tensors (p+1) := by
  choose c hc using fun j => (h j).property
  refine ⟨fun I => c (I 0) (Fin.tail I), (Z.prepend_expansion _ h ?_).symm⟩
  intro j
  simp [hc]

def contract (p : ℕ) : (Idx r → Z.tensors p) →ₗ[S r] Z.tensors (p+1) :=
  (Z.prepend p).codRestrict _ Z.prepend_mem

theorem contract_eval (h : Idx r → Z.tensors p) (a : Z.Args (p+1)) :
    (Z.contract p h).val a = (fun j => (h j).val a.tail) ⬝ᵥ a.v 0 := rfl

theorem contract_surjective (p : ℕ) : Function.Surjective (Z.contract p) := by
  rintro ⟨_,c,rfl⟩
  let h : Idx r → Z.tensors p := fun j =>
    ⟨_, LinearMap.mem_range_self (Z.expansion p) (fun I => c (Fin.cons j I))⟩
  exact ⟨h,Subtype.ext (Z.prepend_expansion c h fun _ => rfl)⟩

end NcCubic.Paper.LowTwist.Variety
