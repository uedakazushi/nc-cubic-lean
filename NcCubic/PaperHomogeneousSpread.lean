/- Descent of two dual-number arcs from an extension field to ℂ.
Only finitely many coefficients and first derivatives of generators
are needed. Specialization at a closed point preserves prescribed
Kronecker-delta values of the derivatives. -/
module
public import NcCubic.PaperToricDual
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
open Infinitesimal
variable {K B : Type} [Field K] [Algebra ℂ K] [CommRing B] [Algebra ℂ B]

theorem specialize (B : Type) [CommRing B] [Algebra ℂ B] [Nontrivial B]
    [Algebra.FiniteType ℂ B] : Nonempty (B →ₐ[ℂ] ℂ) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ m)
  exact ⟨(IsAlgClosed.lift : B ⧸ m →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ m)⟩

theorem spread [Algebra.FiniteType ℂ B] (φ : B →ₐ[ℂ] K) (d e : Derivation ℂ K K) :
    ∃ L : Subalgebra ℂ K, Algebra.FiniteType ℂ L ∧
      ∀ x, φ x ∈ L ∧ d (φ x) ∈ L ∧ e (φ x) ∈ L := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType ℂ B).out
  let t := s.image φ ∪ s.image (fun x => d (φ x)) ∪ s.image (fun x => e (φ x))
  let L := Algebra.adjoin ℂ (t : Set K)
  refine ⟨L,L.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset t),?_⟩
  intro x
  have hx : x ∈ Algebra.adjoin ℂ (s : Set B) := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    have hxs : x ∈ s := hx
    refine ⟨Algebra.subset_adjoin ?_,Algebra.subset_adjoin ?_,Algebra.subset_adjoin ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxs))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxs))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxs)
  | algebraMap c =>
    rw [φ.commutes,Derivation.map_algebraMap,Derivation.map_algebraMap]
    exact ⟨L.algebraMap_mem c,L.zero_mem,L.zero_mem⟩
  | add x y _ _ hx hy =>
    rw [map_add,map_add,map_add]
    exact ⟨L.add_mem hx.1 hy.1,L.add_mem hx.2.1 hy.2.1,L.add_mem hx.2.2 hy.2.2⟩
  | mul x y _ _ hx hy =>
    rw [map_mul,Derivation.leibniz,Derivation.leibniz]
    exact ⟨L.mul_mem hx.1 hy.1,
      L.add_mem (L.mul_mem hx.1 hy.2.1) (L.mul_mem hy.1 hx.2.1),
      L.add_mem (L.mul_mem hx.1 hy.2.2) (L.mul_mem hy.1 hx.2.2)⟩

def arc (φ : B →ₐ[ℂ] K) (d : Derivation ℂ K K)
    (L : Subalgebra ℂ K) (h : ∀ x, φ x ∈ L) (hd : ∀ x, d (φ x) ∈ L) :
    B →ₐ[ℂ] DualNumber L where
  toFun x := pair ⟨φ x,h x⟩ ⟨d (φ x),hd x⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [Derivation.leibniz,mul_comm]
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem arcs [Algebra.FiniteType ℂ B] (φ : B →ₐ[ℂ] K) (a b : B)
    (d e : Derivation ℂ K K) (ha : d (φ a) = 1) (hb : d (φ b) = 0)
    (ha' : e (φ a) = 0) (hb' : e (φ b) = 1) :
    ∃ ξ η : B →ₐ[ℂ] DualNumber ℂ,
      (reduce ℂ).comp ξ = (reduce ℂ).comp η ∧
      (ξ a).snd = 1 ∧ (ξ b).snd = 0 ∧ (η a).snd = 0 ∧ (η b).snd = 1 := by
  obtain ⟨L,hL,H⟩ := spread φ d e
  obtain ⟨w⟩ := specialize L
  let ξ := (dualMap w).comp (arc φ d L (fun x => (H x).1) (fun x => (H x).2.1))
  let η := (dualMap w).comp (arc φ e L (fun x => (H x).1) (fun x => (H x).2.2))
  refine ⟨ξ,η,AlgHom.ext (fun _ => rfl),?_,?_,?_,?_⟩
  · exact (congrArg w (show (⟨d (φ a),(H a).2.1⟩ : L) = 1 from Subtype.ext ha)).trans (map_one w)
  · exact (congrArg w (show (⟨d (φ b),(H b).2.1⟩ : L) = 0 from Subtype.ext hb)).trans (map_zero w)
  · exact (congrArg w (show (⟨e (φ a),(H a).2.2⟩ : L) = 0 from Subtype.ext ha')).trans (map_zero w)
  · exact (congrArg w (show (⟨e (φ b),(H b).2.2⟩ : L) = 1 from Subtype.ext hb')).trans (map_one w)

end NcCubic.Paper.Homogeneous
