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

/-- Distinct positive integers of a given cardinality have product at least its factorial. -/
private theorem factorial_le_finite_product (S : Finset ℕ) (positive : ∀ i ∈ S, 0 < i) :
    S.card.factorial ≤ ∏ i ∈ S, i := by
  induction S using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let b := s.max' ne
      have mem : b∈s := s.max'_mem ne
      have incl : s ⊆ Icc 1 b := fun i m => mem_Icc.mpr ⟨positive i m, s.le_max' i m⟩
      have size : s.card ≤ b := by simpa using card_le_card incl
      have ind := ih (s.erase b) (erase_ssubset mem) (fun i m => positive i (mem_of_mem_erase m))
      have recard : (s.erase b).card+1=s.card := card_erase_add_one mem
      calc
        s.card.factorial = s.card*(s.erase b).card.factorial := by
          calc
            s.card.factorial = ((s.erase b).card+1).factorial := congrArg Nat.factorial recard.symm
            _ = _ := by rw [Nat.factorial_succ,recard]
        _ ≤ b*(∏ i ∈ s.erase b, i) := Nat.mul_le_mul size ind
        _ = _ := by rw [Nat.mul_comm,Finset.prod_erase_mul _ _ mem]
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp

private theorem factorial_omega_le {n : ℕ} (hn : 0<n) : (ω n).factorial ≤ n := by
  rw [omega_eq]
  exact (factorial_le_finite_product n.primeFactors (fun _ m => Nat.pos_of_mem_primeFactors m)).trans
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

/-- If the cofactor of a multiple of 2^a is below k!, that multiple cannot
carry more than k distinct primes. Every run of length 2^a hits such a multiple. -/
theorem grid_upper (x a k : ℕ) (hx : 2 ≤ x)
    (threshold : (k : ℝ) ≤ Real.log (Real.log (x : ℝ)))
    (spacing : 2*x < 2^a*k.factorial) : Erdos452.largeOmegaIntervalLength x < 2^a := by
  classical
  let D : ℕ := 2^a
  have posD : 0<D := pow_pos (by decide) _
  by_contra! long
  let L := Erdos452.largeOmegaIntervalLength x
  have Ln : L ≠ 0 := by change D ≤ L at long; omega
  have ⟨s,ls,us,valid⟩ := Nat.findGreatest_of_ne_zero (P := fun l => ∃ s : ℕ, x ≤ s ∧ s+l ≤ 2*x+1 ∧
    ∀ n ∈ Ico s (s+l), Real.log (Real.log (n : ℝ)) < (ω n : ℝ)) (n:=x+1) (m:=L) rfl Ln
  obtain ⟨w,lw,uw,div⟩ : ∃ w : ℕ, s≤w ∧ w<s+D ∧ D∣w := by
    by_cases rem : s%D=0
    · exact ⟨s,le_rfl,by omega,Nat.dvd_of_mod_eq_zero rem⟩
    · have small := Nat.mod_lt s posD
      exact ⟨D-s%D+s,by omega,by omega,residue_zero posD⟩
  change D ≤ L at long
  have wh : w∈Ico s (s+L) := mem_Ico.mpr ⟨lw,by omega⟩
  have wp : 0<w := by omega
  obtain ⟨v,hv⟩ := div
  have vp : 0<v := by
    by_contra! hz
    have vz : v=0 := Nat.le_zero.mp hz
    rw [vz,Nat.mul_zero] at hv
    omega
  have coeff : v < k.factorial := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    rw [← hv]
    exact lt_of_le_of_lt (by omega : w≤2*x) spacing
  have vcount : ω v < k := by
    by_contra! bad
    exact (not_le_of_gt coeff) ((Nat.factorial_le bad).trans (factorial_omega_le vp))
  have support : w.primeFactors ⊆ insert 2 v.primeFactors := by
    intro p mp
    have pr := Nat.prime_of_mem_primeFactors mp
    have dv := Nat.dvd_of_mem_primeFactors mp
    rw [hv] at dv
    obtain l|r := pr.dvd_mul.mp dv
    · have two := pr.dvd_of_dvd_pow l
      exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp two))
    · exact mem_insert_of_mem (pr.mem_primeFactors r vp.ne')
  have wc : ω w ≤ k := by
    rw [omega_eq] at vcount ⊢
    have cc := (card_le_card support).trans (card_insert_le _ _)
    omega
  have rx : (1:ℝ)<x := by exact_mod_cast (by omega : 1<x)
  have wlog := Real.log_le_log (Real.log_pos rx) (Real.log_le_log (by linarith) (show (x:ℝ)≤w by exact_mod_cast ls.trans lw))
  exact (not_lt_of_ge ((by exact_mod_cast wc : (ω w : ℝ) ≤ k).trans (threshold.trans wlog))) (valid w wh)

/-- Shared primes save precisely `floor(h/p)−1` prime assignments for each prime
at most h when the initial cover is centered one before the interval. -/
theorem floor_savings_lower (x y h k : ℕ) (hx : 2 ≤ x) (hy : h ≤ y)
    (short : h < (k+1).factorial) (room : primorial y + h ≤ x+1)
    (cutoff : Real.log (Real.log ((2*x : ℕ) : ℝ)) < (k : ℝ))
    (budget : h*k ≤ y.primeCounting + ∑ p ∈ Nat.primesLE h, (h/p - 1)) :
    h ≤ Erdos452.largeOmegaIntervalLength x := by
  classical
  let B := Nat.primesLE h
  let P := Nat.primesLE y
  let C (i : ℕ) := B.filter fun p => p ∣ i+1
  have sub : B ⊆ P := fun p m => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp m).1.trans hy,(Nat.mem_primesLE.mp m).2⟩
  have localBound (i : Fin h) : (C i).card ≤ k := by
    have subc : C i ⊆ (i.val+1).primeFactors := by
      intro p m
      obtain ⟨pm,dv⟩ := mem_filter.mp m
      exact (Nat.mem_primesLE.mp pm).2.mem_primeFactors dv (Nat.succ_ne_zero _)
    have le_w : (C i).card ≤ ω (i.val+1) := (card_le_card subc).trans_eq (omega_eq _).symm
    by_contra! big
    have ord := (Nat.factorial_le (show k+1 ≤ ω (i.val+1) by omega)).trans (factorial_omega_le (Nat.succ_pos i.val))
    have ih := i.isLt
    omega
  have pairs : (∑ i : Fin h, (C i.val).card) = ∑ p ∈ B, h/p := by
    calc
      (∑ i : Fin h, (C i.val).card) = ∑ i ∈ range h, (C i).card  := by
        rw [Finset.sum_fin_eq_sum_range]
        apply sum_congr rfl
        intro i m
        simp [mem_range.mp m]
      _ = ∑ i ∈ range h, ∑ p ∈ B, (if p ∣ i+1 then 1 else 0) := by simp [C]
      _ = ∑ p ∈ B, ∑ i ∈ range h, (if p ∣ i+1 then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ B, h/p := by simp [Nat.card_multiples]
  have saved : (∑ p ∈ B, (h/p-1)) = (∑ p ∈ B, h/p)-B.card := by
    rw [Finset.sum_tsub_distrib]
    · simp
    · intro p m
      exact Nat.div_pos (Nat.mem_primesLE.mp m).1 (Nat.mem_primesLE.mp m).2.pos
  have cuts : (∑ i : Fin h, (k-(C i.val).card)) = h*k-(∑ p ∈ B, h/p) := by
    rw [sum_tsub_distrib _ (fun i _ => localBound i),pairs]
    simp
  have raw : h*k ≤ P.card + (∑ p ∈ B, h/p)-B.card := by
    change h*k ≤ y.primeCounting + (∑ p ∈ B, (h/p-1)) at budget
    rw [saved] at budget
    have incl : B.card ≤ ∑ p ∈ B, h/p := by
      calc B.card = ∑ p ∈ B, 1 := by simp
           _ ≤ _ := sum_le_sum (fun p m => Nat.div_pos (Nat.mem_primesLE.mp m).1 (Nat.mem_primesLE.mp m).2.pos)
    have pc : P.card = y.primeCounting := Nat.primesLE_card_eq_primeCounting _
    omega
  apply deficit_budget_lower x h k P B (fun _ => 1) hx (fun p m => (Nat.mem_primesLE.mp m).2) sub room cutoff
  simp only [Nat.add_comm 1]
  change (∑ i : Fin h, (k-(C i.val).card)) ≤ (P\B).card
  rw [cuts,card_sdiff_of_subset sub]
  have bc := card_le_card sub
  omega

private theorem capacity_one (h p r : ℕ) : ((range h).filter fun i => p ∣ r+i).card ≤ (h-1)/p+1 := by
  let S := (range h).filter fun i => p ∣ r+i
  have mapto : Set.MapsTo (fun i => i/p) (↑S : Set ℕ) (↑(range ((h-1)/p+1)) : Set ℕ) := by
    intro i m
    have ih := mem_range.mp (mem_filter.mp m).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i≤h-1)))
  have inj : (↑S : Set ℕ).InjOn (fun i => i/p) := by
    intro i mi j mj same
    change i/p = j/p at same
    have ai := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp mi).2
    have aj := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp mj).2
    have eq := Nat.ModEq.add_left_cancel' r (ai.trans aj.symm)
    change i%p = j%p at eq
    calc i = i%p+p*(i/p) := (Nat.mod_add_div i p).symm
         _ = j%p+p*(j/p) := by rw [eq,same]
         _ = j := Nat.mod_add_div j p
  simpa only [card_range] using card_le_card_of_injOn (fun i => i/p) mapto inj

/-- Necessary capacity for every CRT with one arbitrary residue per modulus;
primality, room in the dyadic interval and any choice of phases are unnecessary. -/
theorem wheel_capacity (h k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ)
    (cover : ∀ i < h, k ≤ (P.filter fun p => p ∣ r p+i).card) :
    h*k ≤ P.card + ∑ p ∈ P, (h-1)/p := by
  calc h*k = ∑ _ ∈ range h, k := by simp
       _ ≤ ∑ i ∈ range h, (P.filter fun p => p ∣ r p+i).card := sum_le_sum (fun i hi => cover i (mem_range.mp hi))
       _ = ∑ p ∈ P, ((range h).filter fun i => p ∣ r p+i).card := by
         calc
           _ = ∑ i ∈ range h, ∑ p ∈ P, (if p ∣ r p+i then 1 else 0) := by simp
           _ = ∑ p ∈ P, ∑ i ∈ range h, (if p ∣ r p+i then 1 else 0) := sum_comm
           _ = _ := by simp
       _ ≤ ∑ p ∈ P, ((h-1)/p+1) := sum_le_sum (fun p _ => capacity_one h p (r p))
       _ = _ := by simp [sum_add_distrib,Nat.add_comm]

private theorem cutoff_192 {x : ℕ} (lo : 2≤x) (hi : x≤2^192) :
    Real.log (Real.log ((2*x : ℕ) : ℝ)) < (5 : ℝ) := by
  have pos : (1:ℝ) < (↑(2*x : ℕ) : ℝ) := by exact_mod_cast (by omega : 1<2*x)
  apply (Real.log_lt_iff_lt_exp (Real.log_pos pos)).mpr
  have bound : (↑(2*x : ℕ) : ℝ) ≤ (2:ℝ)^193 := by
    exact_mod_cast (by omega : 2*x ≤ 2^193)
  have logbound := Real.log_le_log (by linarith) bound
  rw [Real.log_pow] at logbound
  have powb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show (2.7:ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 5
  have e5 : Real.exp (5:ℝ) = (Real.exp 1)^5 := by
    simpa using Real.exp_nat_mul 1 5
  have exlo : (140:ℝ) < Real.exp 5 := by
    rw [e5]
    exact lt_of_lt_of_le (by norm_num : (140:ℝ)<2.7^5) powb
  have loghi : Real.log ((2*x : ℕ) : ℝ) < 140 := by
    have num : ((193:ℕ) : ℝ)*Real.log 2 < 140 := by
      calc
        _ < (193:ℝ)*0.6931471808 := mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num)
        _ < 140 := by norm_num
    exact logbound.trans_lt num
  exact loghi.trans exlo

/-- For every x between the specified powers of two the first 26 primes suffice for
six consecutive integers, all with at least five distinct prime divisors. -/
theorem six_between_powers {x : ℕ} (lo : 2^128≤x) (hi : x≤2^192) :
    6 ≤ Erdos452.largeOmegaIntervalLength x := by
  have hx : 2≤x := by omega
  apply deficit_budget_lower x 6 5 (Nat.primesLE 101) {2,3,5} (fun _ => 0) hx
    (fun _ m => (Nat.mem_primesLE.mp m).2) (by decide +kernel) _ (cutoff_192 hx hi) (by decide +kernel)
  have size : (∏ p∈Nat.primesLE 101, p)+6 ≤ 2^128 := by decide +kernel
  omega

end OMA.Wheel452
#print axioms OMA.Wheel452.omega_run_from_wheel
#print axioms OMA.Wheel452.deficit_budget_lower
#print axioms OMA.Wheel452.prime_budget_lower
#print axioms OMA.Wheel452.analytic_lower
#print axioms OMA.Wheel452.grid_upper
#print axioms OMA.Wheel452.floor_savings_lower
#print axioms OMA.Wheel452.wheel_capacity
#print axioms OMA.Wheel452.six_between_powers
