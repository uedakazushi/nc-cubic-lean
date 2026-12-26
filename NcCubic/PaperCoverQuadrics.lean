/- An arbitrary family of quadrics with isolated zero over the origin of the
parameter space is a finite free cover of degree two per equation. -/
module
public import NcCubic.PaperCoverBasis
public import NcCubic.PaperCoverMonomial

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial RingTheory.Sequence FermatThickening
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ α τ : Type*} [Field K]

def enumerate (α : Type*) [Fintype α] : List α :=
  List.ofFn (Fintype.equivFin α).symm

@[simp] theorem mem_enumerate [Fintype α] (i : α) : i ∈ enumerate α :=
  List.mem_ofFn.mpr ((Fintype.equivFin α).symm.surjective i)

@[simp] theorem length_enumerate [Fintype α] : (enumerate α).length = Fintype.card α :=
  List.length_ofFn

theorem ideal_enumerate {R : Type*} [CommRing R] [Fintype α] (g : α → R) :
    Ideal.ofList ((enumerate α).map g) = Ideal.span (Set.range g) := by
  unfold Ideal.ofList
  congr 1
  ext x
  simp [Set.mem_range]

variable (e : α ⊕ τ ≃ σ) (g : α → MvPolynomial σ K)

def IsQuadraticFamily : Prop :=
  (∀ i, (g i).IsHomogeneous 2) ∧
    ∀ x : σ → K, (∀ j : τ, x (e (.inr j)) = 0) → (∀ i, eval x (g i) = 0) → x = 0

theorem squareFamily : IsQuadraticFamily e (activeSquares e (K := K)) := by
  refine ⟨fun i => isHomogeneous_X_pow _ _, fun x hx hg => ?_⟩
  funext i
  obtain ⟨a,rfl⟩ := e.surjective i
  cases a with
  | inl i => simpa [activeSquares] using hg i
  | inr j => exact hx j

variable [Fintype σ] [Fintype α] [Fintype τ]

theorem parameters_of_quadrics (h : IsQuadraticFamily e g) :
    IsParameterList (((enumerate α).map g) ++ (enumerate τ).map (parameters e)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using Fintype.card_congr e
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨2,by decide,h.1 i⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨1,by decide,isHomogeneous_X _ _⟩
  · intro x hx
    apply h.2 x
    · intro j
      simpa [parameters] using hx (parameters e j) (by simp)
    · intro i
      exact hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, mem_enumerate i, rfl⟩))

variable [IsAlgClosed K]

theorem regular_quadrics (h : IsQuadraticFamily e g) :
    RingTheory.Sequence.IsRegular (MvPolynomial σ K) ((enumerate α).map g) :=
  regular_prefix (parameters_of_quadrics e g h).regular

theorem quadratic_homogeneous {K σ α : Type*} [Field K] (q : α → MvPolynomial σ K)
    (hq : ∀ i, (q i).IsHomogeneous 2) :
    (Ideal.span (Set.range q)).IsHomogeneous (homogeneousSubmodule σ K) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i,rfl⟩
  exact ⟨2,hq i⟩

def specialFiber (e : α ⊕ τ ≃ σ) (g : α → MvPolynomial σ K) : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range g) ⊔ Ideal.span (Set.range (parameters e))

/-- Compare the special fiber with the monomial model as vector spaces. -/
def specialFiberEquiv (h : IsQuadraticFamily e g) :
    (MvPolynomial σ K ⧸ specialFiber e g) ≃ₗ[K] Transverse K α := by
  let ts : List (MvPolynomial σ K × MvPolynomial σ K) := (enumerate α).map (fun i => (g i, activeSquares e i)) ++
    (enumerate τ).map (fun j => (parameters e j, parameters e j))
  have h₁ : ts.map Prod.fst = (enumerate α).map g ++ (enumerate τ).map (parameters e) := by
    simp [ts, Function.comp_def]
  have h₂ : ts.map Prod.snd = (enumerate α).map (activeSquares e) ++
      (enumerate τ).map (parameters e) := by
    simp [ts, Function.comp_def]
  have ht : ∀ t ∈ ts, ∃ d, t.1.IsHomogeneous d ∧ t.2.IsHomogeneous d := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨2, h.1 i, (squareFamily e).1 i⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨1, isHomogeneous_X _ _, isHomogeneous_X _ _⟩
  have hr₁ : IsWeaklyRegular (MvPolynomial σ K) (ts.map Prod.fst) := by
    rw [h₁]
    exact (parameters_of_quadrics e g h).regular.toIsWeaklyRegular
  have hr₂ : IsWeaklyRegular (MvPolynomial σ K) (ts.map Prod.snd) := by
    rw [h₂]
    exact (parameters_of_quadrics e _ (squareFamily e)).regular.toIsWeaklyRegular
  have he₁ : specialFiber e g = Ideal.ofList (ts.map Prod.fst) := by
    rw [h₁, Ideal.ofList_append, ideal_enumerate, ideal_enumerate]
    rfl
  have he₂ : Ideal.ofList (ts.map Prod.snd) = squareFiber e K := by
    rw [h₂, Ideal.ofList_append, ideal_enumerate, ideal_enumerate]
    rfl
  exact (Ideal.quotientEquivAlgOfEq K he₁).toLinearEquiv.trans
    ((comparison ts ht hr₁ hr₂).trans ((Ideal.quotientEquivAlgOfEq K he₂).toLinearEquiv.trans
      (squareFiberEquiv e K).toLinearEquiv))

theorem free_quadrics (h : IsQuadraticFamily e g) :
    HasParameterBasis (fun j => e (.inr j)) (Ideal.span (Set.range g)) (α → Fin 2) := by
  classical
  have b := (transverseBasis K α).map (specialFiberEquiv e g h).symm
  rw [← ideal_enumerate]
  refine lift_basis _ _ ?_ (enumerate τ) mem_enumerate
    (parameters_of_quadrics e g h).regular.toIsWeaklyRegular ?_
  · rw [ideal_enumerate]
    exact quadratic_homogeneous _ h.1
  · rw [ideal_enumerate]
    exact b

end NcCubic.Paper.CriticalCover
