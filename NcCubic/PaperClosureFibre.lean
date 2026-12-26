/- Use constancy on an individual leaf to identify its actual homogeneous
ideal with a prime complete intersection, in both cases of A-v66. -/
module
public import NcCubic.PaperClosureSystems
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open BlockRank MvPolynomial Integrals Fibres Log CriticalCover
variable {k m : ℕ}

/-- The weighted ratios are fixed even if the chosen leaf is just one
analytic component of the regular part of its fibre. -/
def Fixed (f : Potentials k m) (S : Set (Point k m)) (x : Space k m) : Prop :=
  ∀ y ∈ coneOver S, ∃ a : ℂ, a ≠ 0 ∧
    (∀ j, y (.inr j) = a * x (.inr j)) ∧
    ∀ s, eval y (part f s) = a^3 * eval x (part f s)

theorem fixed_leaf {F : Poly k m} {f : Potentials k m} {S : Set (Point k m)}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hk : 0 < k) (hs : SymplecticLeaf F f S)
    {x : Space k m} (hx : x ∈ coneOver S) : Fixed f S x := by
  obtain ⟨hx,hpx⟩ := hx
  have hv (y : Space k m) (hy : y ≠ 0) (h : Projectivization.mk ℂ y hy ∈ S) :
      values (system f) y ≠ 0 :=
    ((regular_iff hsum hf y).mp (hs.charts y hy h).2.1).2
  have hr (p : S) : rankAt F p.val = 2*k := by
    have hp := p.property
    rw [← Projectivization.mk_rep p.val] at hp
    exact (regular_ranks p.val.rep_nonzero (hs.charts _ _ hp).2.1).2
  have hloc : IsLocallyConstant (projectiveMap (system f) (weight_system hf) ∘
      (Subtype.val : S → Point k m)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun p =>
      (hs.integral p).constant hsum hf hF hk (hr p)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs.connected.isPreconnected
  rintro y ⟨hy,hpy⟩
  have he : partialPoint (values (system f) y) = partialPoint (values (system f) x) :=
    hloc.apply_eq_of_preconnectedSpace ⟨_,hpy⟩ ⟨_,hpx⟩
  rw [partialPoint_of_ne (hv y hy hpy),partialPoint_of_ne (hv x hx hpx),Option.some.injEq,
    point_eq] at he
  obtain ⟨a,ha,he⟩ := he
  refine ⟨a,ha,?_,fun s => (congrFun he (.inr s)).symm⟩
  intro j
  simpa [scale,weight,values,system] using (congrFun he (.inl j)).symm

def centerRatios (x : Space k (m+1)) (j : Fin (m+1)) := x (.inr j) / x (.inr 0)

def pivot (k : ℕ) : (m : ℕ) → Base (k+1) m
  | 0 => .inr 0
  | _+1 => .inl 0

def ratios (f : Potentials (k+1) m) (x : Space (k+1) m) (s : Fin (k+1)) : ℂ :=
  eval x (part f s) / (eval x (system f (pivot k m))) ^ (if m = 0 then 1 else 3)

theorem ratio_sum {F : Poly (k+1) m} {f : Potentials (k+1) m} (hsum : F = ∑ s, part f s)
    {x : Space (k+1) m} (hx : eval x F = 0) : ∑ s, ratios f x s = 0 := by
  simp only [ratios,← Finset.sum_div,← map_sum,← hsum,hx,zero_div]

theorem center_closed {F : Poly (k+1) (m+1)} {f : Potentials (k+1) (m+1)}
    {S : Set (Point (k+1) (m+1))} (h : SmoothPlanes f) (hs : SymplecticLeaf F f S)
    {x : Space (k+1) (m+1)} (hc : Fixed f S x) (h0 : x (.inr 0) ≠ 0) :
    centerRatios x 0 = 1 ∧ ∃ I, ClosureIn S (linear (k+1) (centerRatios x))
      (centerEquations f (centerRatios x) (ratios f x)) I := by
  have h1 : centerRatios x 0 = 1 := div_self h0
  have hlin : coneOver S ⊆ (linear (k+1) (centerRatios x)).range := by
    intro y hy
    obtain ⟨a,_,ha,_⟩ := hc y hy
    apply linear_range
    intro j
    rw [ha,ha,centerRatios]
    field_simp
  refine ⟨h1,_,closure_in hs (linear_injective _ h1) hlin
    (center_system h _ _) (by simp [BlockIndex]; omega) ?_⟩
  intro y hy s
  obtain ⟨a,_,ha,he⟩ := hc _ hy
  have ht := ha 0
  rw [linear_center,h1,one_mul] at ht
  rw [center_eval,he,ht]
  simp only [ratios,pivot,system,Sum.elim_inl,eval_X,Nat.succ_ne_zero,↓reduceIte]
  field_simp
  ring

theorem pure_closed {F : Poly (k+1) 0} {f : Potentials (k+1) 0}
    {S : Set (Point (k+1) 0)} (h : SmoothPlanes f) (hs : SymplecticLeaf F f S)
    {x : Space (k+1) 0} (hc : Fixed f S x) (h0 : eval x (part f 0) ≠ 0) :
    ratios f x 0 = 1 ∧ ∃ I, ClosureIn S LinearMap.id (pureEquations f (ratios f x)) I := by
  have h1 : ratios f x 0 = 1 := by
    simpa [ratios,pivot,system] using div_self h0
  have hlin : coneOver S ⊆ (LinearMap.id : Space (k+1) 0 →ₗ[ℂ] Space (k+1) 0).range :=
    fun y _ => ⟨y,rfl⟩
  refine ⟨h1,_,closure_in hs (fun _ _ he => he) hlin
    (pure_system h _) (by simp [BlockIndex]; omega) ?_⟩
  intro y hy s
  obtain ⟨a,_,_,he⟩ := hc y hy
  rw [pure_eval,he,he]
  simp only [ratios,pivot,system,Sum.elim_inr,↓reduceIte,pow_one]
  field_simp
  ring

/-- In the notation of A-v66 there are K = k+1 blocks. When m = 0 the
linear map is the identity on 3K coordinates and there are K−1 cubic
equations. When m > 0 the map inserts u = ct, leaving 3K+1 coordinates
and K cubic equations. In both cases the closure dimension is 2K. -/
def Description (f : Potentials (k+1) m) (S : Set (Point (k+1) m))
    (x : Space (k+1) m) : Prop :=
  match m,f,S,x with
  | 0,f,S,x => ratios f x 0 = 1 ∧ ∃ I, ClosureIn S LinearMap.id (pureEquations f (ratios f x)) I
  | _+1,f,S,x => centerRatios x 0 = 1 ∧ ∃ I, ClosureIn S (linear (k+1) (centerRatios x))
      (centerEquations f (centerRatios x) (ratios f x)) I

theorem description {F : Poly (k+1) m} {f : Potentials (k+1) m}
    {S : Set (Point (k+1) m)} (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3)
    (h : SmoothPlanes f) (hs : SymplecticLeaf F f S) {x : Space (k+1) m}
    (hx : x ∈ coneOver S) (hp : eval x (system f (pivot k m)) ≠ 0) : Description f S x := by
  have hc := fixed_leaf hsum h.1 hF (Nat.succ_pos _) hs hx
  cases m with
  | zero => exact pure_closed h hs hc hp
  | succ m => exact center_closed h hs hc (by simpa [pivot,system] using hp)

end NcCubic.Paper.Closure
