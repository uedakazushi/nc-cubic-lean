/- Vectors proportional off a closed set of codimension at least two.
The coordinate ideal replaces a choice of rational ratios. -/
module
public import NcCubic.PaperZeroCIHartogs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
variable {ι A : Type} [CommRing A] {p v w : ι → A}

def Parallel (v w : ι → A) : Prop := ∀ i j, v i * w j = w i * v j

theorem Parallel.symm (h : Parallel v w) : Parallel w v := fun i j => (h i j).symm
theorem Parallel.smul (h : Parallel v w) (a : A) : Parallel v (a • w) := by
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm,h, mul_assoc]

theorem Parallel.map {B : Type} [CommRing B] (h : Parallel v w) (f : A →+* B) :
    Parallel (f ∘ v) (f ∘ w) := by
  intro i j
  simp only [Function.comp_apply,← map_mul,h i j]

def entries (v : ι → A) : Ideal A := Ideal.span (Set.range v)
def FreeAway (m : Ideal A) (v : ι → A) : Prop := m ≤ (entries v).radical

theorem entry (v : ι → A) (i : ι) : v i ∈ entries v := Ideal.subset_span ⟨i,rfl⟩

theorem free_iff (m : Ideal A) :
    FreeAway m v ↔ ∀ P : Ideal A, P.IsPrime → ¬m ≤ P → ∃ i, v i ∉ P := by
  unfold FreeAway
  rw [Ideal.radical_eq_sInf,le_sInf_iff]
  constructor
  · intro h P hp hn
    by_contra! hv
    exact hn (h P ⟨Ideal.span_le.mpr (Set.range_subset_iff.mpr hv),hp⟩)
  · rintro h P ⟨he,hp⟩
    by_contra hn
    obtain ⟨i,hi⟩ := h P hp hn
    exact hi (he (entry v i))

section
variable [IsDomain A] {m : Ideal A}

theorem Parallel.trans (hp : p ≠ 0) (h : Parallel v p) (k : Parallel p w) :
    Parallel v w := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hp
  intro i j
  apply mul_left_cancel₀ (show p a ≠ 0 from ha)
  calc
    p a * (v i * w j) = v i * (p a * w j) := mul_left_comm _ _ _
    _ = v i * (w a * p j) := by rw [k]
    _ = w a * (v i * p j) := mul_left_comm _ _ _
    _ = w a * (p i * v j) := by rw [h]
    _ = p a * (w i * v j) := by rw [← mul_assoc,← k,mul_assoc]

variable (hd : (2 : ℕ∞) ≤ Module.depth A m A)

include hd in
theorem regular_element : ∃ x ∈ m, x ≠ 0 := by
  obtain ⟨x,hx,_,_,h,_⟩ := ResidualZero.Hartogs.regular_pair hd
  exact ⟨x,hx,fun h0 => one_ne_zero (α := A)
    (h (show x • (1 : A) = x • (0 : A) by rw [h0,zero_smul,zero_smul]))⟩

theorem FreeAway.ne (hv : FreeAway m v) (hm : ∃ x ∈ m, x ≠ 0) : v ≠ 0 := by
  obtain ⟨x,hx,hne⟩ := hm
  obtain ⟨i,hi⟩ := (free_iff m).mp hv ⊥ inferInstance (fun h => hne (h hx))
  exact fun h => hi (h.symm ▸ (zero_mem (⊥ : Ideal A) : (0 : ι → A) i ∈ (⊥ : Ideal A)))

include hd in
theorem factor (hv : FreeAway m v) (h : Parallel v w) : ∃ a : A, a • v = w := by
  let f := LinearMap.toSpanSingleton A (ι → A) v
  obtain ⟨x,hx,hne⟩ := regular_element hd
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hv.ne ⟨x,hx,hne⟩)
  have hinj : Function.Injective f :=
    fun _ _ hh => mul_right_cancel₀ (show v i ≠ 0 from hi) (congrFun hh i)
  have htors : ∀ z : ι → A, (∀ r ∈ m, ∃ n : ℕ, r^n • z = 0) → z = 0 := by
    intro z hz
    obtain ⟨n,hn⟩ := hz x hx
    exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n hne)
  have hle : entries v ≤ (f.range.colon {w}) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_colon_singleton]
    exact ⟨w j,funext (fun k => (h j k).symm)⟩
  apply ResidualZero.Hartogs.saturated hd f hinj htors w
  intro r hr
  obtain ⟨n,hn⟩ := hv hr
  exact ⟨n,(Submodule.mem_colon_singleton.mp (hle hn))⟩

end
end NcCubic.Paper.Polar
