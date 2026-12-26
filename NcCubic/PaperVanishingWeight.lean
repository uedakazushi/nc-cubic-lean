/- A tensor of nonpositive weight on the cone is the restriction of a
constant tensor. For alternating tensors, alternate on the ambient
vector space; this is needed before differentiating the Euler identity. -/
module

public import NcCubic.PaperVanishingTensorDepth

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
variable {r n p : ℕ} {Z : Variety r n}

theorem radial_specialize (x : Vec r) (f : S r) (m : ℕ) (c : ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → t^m * eval (t • x) f = c) : (0 : ℂ)^m * eval 0 f = c := by
  let A : S r →ₐ[ℂ] Polynomial ℂ :=
    aeval (fun i => Polynomial.X * Polynomial.C (x i))
  have he (t : ℂ) : Polynomial.eval t (A f) = eval (t • x) f := by
    have ha : (Polynomial.aeval t).comp A = aeval (t • x) := by
      apply algHom_ext
      intro j
      simp [A]
      exact mul_comm ..
    exact DFunLike.congr_fun ha f
  have hh : Polynomial.X ^ m * A f = Polynomial.C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
    intro t ht
    simp [he,h t ht.2]
  have hh' := congrArg (Polynomial.eval 0) hh
  simpa [he] using hh'

def Args.scale (a : Z.Args p) (t : ℂ) (ht : t ≠ 0) : Z.Args p :=
  ⟨Variety.scale a.x t ht,a.v,fun i => by rw [scale_tangent]; exact a.mem i⟩

def Args.perm (a : Z.Args p) (σ : Equiv.Perm (Fin p)) : Z.Args p :=
  ⟨a.x,a.v ∘ σ,fun i => a.mem (σ i)⟩

def Nonpositive (u : Z.Value p) : Prop :=
  ∃ m : ℕ, ∀ (a : Z.Args p) (t : ℂ) (ht : t ≠ 0), t^m * u (a.scale t ht) = u a

def Skew (u : Z.Value p) : Prop :=
  ∀ (a : Z.Args p) (σ : Equiv.Perm (Fin p)), u (a.perm σ) = Equiv.Perm.sign σ • u a

def Horizontal (u : Z.Value p) : Prop :=
  ∀ (a : Z.Args p) (i : Fin p), a.v i = a.x.coord → u a = 0

abbrev Multi (r p : ℕ) := MultilinearMap ℂ (fun _ : Fin p => Vec r) ℂ
abbrev Alt (r p : ℕ) := (Vec r) [⋀^Fin p]→ₗ[ℂ] ℂ

def component (I : Fin p → Idx r) : Multi r p :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin p) ℂ).compLinearMap
    (fun i => LinearMap.proj (I i))

theorem constant_tensor (hp : p < n) (u : Z.Value p) (hr : Z.Regular u) (hw : Nonpositive u) :
    ∃ A : Multi r p, ∀ a : Z.Args p, A a.v = u a := by
  obtain ⟨c,rfl⟩ := Z.polynomial hp u hr
  obtain ⟨m,hm⟩ := hw
  refine ⟨(0 : ℂ)^m • ∑ I, eval 0 (c I) • component I,?_⟩
  intro a
  let f := ∑ I, c I * C (∏ i, a.v i (I i))
  have he := radial_specialize a.x.coord f m (Z.expansion p c a) (by
    intro t ht
    simpa [f,expansion,Args.scale,scale] using hm a t ht)
  simpa [f,sum_apply,component,MultilinearMap.mkPiAlgebra_apply] using he

theorem constant_alt (hp : p < n) (u : Z.Value p) (hr : Z.Regular u)
    (hw : Nonpositive u) (hs : Skew u) :
    ∃ A : Alt r p, ∀ a : Z.Args p, A a.v = u a := by
  obtain ⟨T,hT⟩ := constant_tensor hp u hr hw
  let k := Fintype.card (Equiv.Perm (Fin p))
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(k : ℂ)⁻¹ • MultilinearMap.alternatization T,?_⟩
  intro a
  rw [smul_apply,MultilinearMap.alternatization_apply]
  have ha (σ : Equiv.Perm (Fin p)) :
      Equiv.Perm.sign σ • (MultilinearMap.domDomCongr σ T) a.v = u a := by
    change Equiv.Perm.sign σ • T (a.perm σ).v = u a
    rw [hT,hs,← mul_smul,Int.units_mul_self,one_smul]
  simp_rw [ha]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ hk]

end NcCubic.Paper.LowTwist.Variety
