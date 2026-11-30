import FormalConjectures.ErdosProblems.«452»
import Mathlib

/-! Quantitative CRT constructions for Erdős problem 452. -/
namespace OMA.Wheel452
open Finset
open scoped ArithmeticFunction.omega

private theorem omega_eq (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

/-- Every offset has at least `k` prime divisors prescribed by the CRT.
One small prime can cover several offsets with the same residue. -/
theorem omega_run_from_wheel (x h k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ)
    (hx : 2 ≤ x) (hp : ∀ p ∈ P, p.Prime) (room : (∏ p ∈ P, p) + h ≤ x+1)
    (cutoff : Real.log (Real.log ((2*x : ℕ) : ℝ)) < (k : ℝ))
    (cover : ∀ i < h, k ≤ (P.filter fun p => p ∣ r p + i).card) :
    h ≤ Erdos452.largeOmegaIntervalLength x := by
  classical
  let a := fun p : ℕ => r p + p - x%p
  have nz : ∀ p ∈ P, id p ≠ 0 := fun p m => (hp p m).ne_zero
  have cop : Set.Pairwise (↑P : Set ℕ) (fun p q => Nat.Coprime (id p) (id q)) :=
    fun p mp q mq ne => (Nat.coprime_primes (hp p mp) (hp q mq)).mpr ne
  let u := Nat.chineseRemainderOfFinset a id P nz cop
  have bound : u.val < ∏ p ∈ P, p := Nat.chineseRemainderOfFinset_lt_prod a id nz cop
  have startPhase {p : ℕ} (m : p ∈ P) : x+u.val ≡ r p [MOD p] := by
    have rem := Nat.mod_lt x (hp p m).pos
    have hc : x+u.val ≡ x%p + a p [MOD p] := (Nat.mod_modEq x p).symm.add (u.property p m)
    have eq : x%p + a p = r p + p := by dsimp only [a]; omega
    exact hc.trans (eq ▸ (by simp [Nat.ModEq] : r p+p ≡ r p [MOD p]))
  unfold Erdos452.largeOmegaIntervalLength
  apply Nat.le_findGreatest (by omega)
  refine ⟨x+u.val, by omega, by omega, ?_⟩
  intro n mem
  obtain ⟨lo,hi⟩ := mem_Ico.mp mem
  let i := n-(x+u.val)
  have rep : x+u.val+i = n := by dsimp only [i]; omega
  have ih : i < h := by omega
  have sub : (P.filter fun p => p ∣ r p+i) ⊆ n.primeFactors := by
    intro p hm
    obtain ⟨mp,dv⟩ := mem_filter.mp hm
    apply Nat.mem_primeFactors.mpr ⟨hp p mp, ?_, by omega⟩
    rw [← rep]
    exact Nat.modEq_zero_iff_dvd.mp (((startPhase mp).add_right i).trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have nk : k ≤ ω n := (cover i ih).trans ((card_le_card sub).trans_eq (omega_eq n).symm)
  have rlo : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
  have rhi : (n:ℝ) ≤ (↑(2*x : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2*x)
  have logle := Real.log_le_log (Real.log_pos rlo) (Real.log_le_log (by linarith) rhi)
  exact logle.trans_lt (cutoff.trans_le (by exact_mod_cast nk))

private theorem residue_zero {p i : ℕ} (hp : 0 < p) : p ∣ (p-i%p)+i := by
  apply Nat.modEq_zero_iff_dvd.mp
  have bound := Nat.mod_lt i hp
  have eq : (p-i%p)+i%p = p := by omega
  calc
    (p-i%p)+i ≡ (p-i%p)+i%p [MOD p] := (Nat.mod_modEq i p).symm.add_left _
    _ ≡ 0 [MOD p] := by rw [eq]; simp [Nat.ModEq]

/-- Allocate one fresh prime to each uncovered slot, leaving any existing small
prime free to cover its whole residue class. The cost is the sum of the actual
per-offset deficits, including truncation if a position is already saturated. -/
theorem deficit_budget_lower (x h k : ℕ) (P B : Finset ℕ) (r : ℕ → ℕ)
    (hx : 2 ≤ x) (hp : ∀ p ∈ P, p.Prime) (base : B ⊆ P)
    (room : (∏ p ∈ P, p) + h ≤ x+1)
    (cutoff : Real.log (Real.log ((2*x : ℕ) : ℝ)) < (k : ℝ))
    (budget : (∑ i : Fin h, (k-(B.filter fun p => p ∣ r p+i.val).card)) ≤ (P\B).card) :
    h ≤ Erdos452.largeOmegaIntervalLength x := by
  classical
  let C (i : Fin h) := B.filter fun p => p ∣ r p+i.val
  let T := (i : Fin h) × Fin (k-(C i).card)
  have enough : Fintype.card T ≤ (P\B).card := by simpa [T,C,Fintype.card_sigma] using budget
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset enough
  have fresh (t : T) : f t ∈ P ∧ f t ∉ B := mem_sdiff.mp (hf ⟨t,rfl⟩)
  let R := fun p : ℕ => if p ∈ B then r p else if hit : ∃ t : T, f t = p then p - hit.choose.1.val%p else 0
  have residue (t : T) : f t ∣ R (f t) + t.1.val := by
    have hit : ∃ s : T, f s = f t := ⟨t,rfl⟩
    have same : hit.choose = t := f.injective hit.choose_spec
    simp only [R,if_neg (fresh t).2,dif_pos hit,same]
    exact residue_zero (hp _ (fresh t).1).pos
  apply omega_run_from_wheel x h k P R hx hp room cutoff
  intro i hi
  let j : Fin h := ⟨i,hi⟩
  let f' : Fin (k-(C j).card) → ℕ := fun a => f ⟨j,a⟩
  have inj : Function.Injective f' := by
    intro a b e
    exact (Sigma.mk.inj_iff.mp (f.injective e)).2.eq
  let A := univ.image f'
  have ac : A.card = k-(C j).card := by simp [A,card_image_of_injective _ inj]
  have dis : Disjoint (C j) A := by
    rw [Finset.disjoint_left]
    intro p pc pa
    obtain ⟨a,_,rfl⟩ := mem_image.mp pa
    exact (fresh ⟨j,a⟩).2 (mem_filter.mp pc).1
  have sub : C j ∪ A ⊆ P.filter fun p => p ∣ R p+i := by
    intro p m
    rcases mem_union.mp m with cb|ca
    · obtain ⟨pb,dv⟩ := mem_filter.mp cb
      exact mem_filter.mpr ⟨base pb, by simpa [R,pb,j] using dv⟩
    · obtain ⟨a,_,rfl⟩ := mem_image.mp ca
      exact mem_filter.mpr ⟨(fresh ⟨j,a⟩).1,residue ⟨j,a⟩⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,ac] at bound
  omega

/-- Classical construction as a uniform finite inequality, with the moduli chosen
among primes ≤ y; no estimates on unspecified error terms are needed. -/
theorem prime_budget_lower (x y h k : ℕ) (hx : 2 ≤ x)
    (room : primorial y + h ≤ x+1)
    (cutoff : Real.log (Real.log ((2*x : ℕ) : ℝ)) < (k : ℝ))
    (budget : h*k ≤ y.primeCounting) : h ≤ Erdos452.largeOmegaIntervalLength x := by
  apply deficit_budget_lower x h k (Nat.primesLE y) ∅ (fun _ => 0) hx
    (fun p hp => (Nat.mem_primesLE.mp hp).2) (empty_subset _) room cutoff
  simpa [Nat.primesLE_card_eq_primeCounting] using budget

/-- A lower bound involving only x, y and elementary functions. Choosing y close
to log(x/2)/log 4 gives the scale log x/(log log x)^2. -/
theorem analytic_lower (x y : ℕ) (space : 2*4^y ≤ x) :
    ⌊((y : ℝ)*Real.log 2-Real.log (y+1))/Real.log y⌋₊ /
      (⌊Real.log (Real.log ((2*x : ℕ) : ℝ))⌋₊+1) ≤ Erdos452.largeOmegaIntervalLength x := by
  let k := ⌊Real.log (Real.log ((2*x : ℕ) : ℝ))⌋₊+1
  let a := ⌊((y : ℝ)*Real.log 2-Real.log (y+1))/Real.log y⌋₊
  have api : a ≤ y.primeCounting := by simpa [a] using Nat.floor_le_floor (Chebyshev.pi_ge y)
  have pi : y.primeCounting ≤ y+1 := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← card_range (y+1)]
    exact card_le_card (fun p m => mem_range.mpr (by have := (Nat.mem_primesLE.mp m).1; omega))
  have ey : y < 4^y := Nat.lt_pow_self (by decide)
  have hp := primorial_le_four_pow y
  have ak : a/k ≤ a := Nat.div_le_self _ _
  apply prime_budget_lower x y (a/k) k (by omega) (by omega) _ ((Nat.div_mul_le_self a k).trans api)
  dsimp only [k]
  push_cast
  exact Nat.lt_floor_add_one _

end OMA.Wheel452
#print axioms OMA.Wheel452.omega_run_from_wheel
#print axioms OMA.Wheel452.deficit_budget_lower
#print axioms OMA.Wheel452.prime_budget_lower
#print axioms OMA.Wheel452.analytic_lower
