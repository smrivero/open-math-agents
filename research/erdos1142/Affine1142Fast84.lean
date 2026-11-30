import OMASevenFinite
import Mathlib

/-! Verified affine residue covers beyond the Uchiyama–Yorinaga bound.
Every bit of every cover certifies an actual proper divisor of n−2^e. -/
namespace OMA.Affine1142
open Erdos1142
private def indexMask (indices : List ℕ) : ℕ :=
  indices.foldr (fun r mask => (1 <<< r) ||| mask) 0

private def residueMask (a b p k : ℕ) : ℕ :=
  indexMask   ((List.range p).filter fun r =>
    (List.range k).any fun e => (a+b*r) % p == (2 ^ (e + 1)) % p)

private def periodicMask (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | t + 1 =>
    let earlier := periodicMask p mask t
    earlier ||| (earlier <<< (p * 2 ^ t))

private def coveringMask (a b top : ℕ) (rules : List (ℕ × ℕ)) : ℕ :=
  rules.foldr (fun (p, k) mask =>
    periodicMask p (residueMask a b p k) (top.log2 + 1 - p.log2) ||| mask) 0

private def allCovered (mask lo hi : ℕ) : Prop :=
  (mask >>> lo) &&& ((1 <<< (hi + 1 - lo)) - 1) = (1 <<< (hi + 1 - lo)) - 1

private instance (mask lo hi : ℕ) : Decidable (allCovered mask lo hi) := by
  unfold allCovered
  infer_instance

-- Each pair lists a modulus and the highest power of two used with it.
private lemma indexMask_sound {indices : List ℕ} {r : ℕ}
    (h : (indexMask indices).testBit r = true) : r ∈ indices := by
  induction indices with
  | nil => simp [indexMask] at h
  | cons x xs ih =>
    change ((1 <<< x) ||| indexMask xs).testBit r = true at h
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact h.elim (fun he => he ▸ List.mem_cons_self) (fun hxs => List.mem_cons_of_mem _ (ih hxs))

private lemma periodicMask_sound (p mask : ℕ)
    (hmask : ∀ r, mask.testBit r = true → r < p) :
    ∀ t m, (periodicMask p mask t).testBit m = true → mask.testBit (m % p) = true := by
  intro t
  induction t with
  | zero =>
    intro m h
    change mask.testBit m = true at h
    simpa only [Nat.mod_eq_of_lt (hmask m h)] using h
  | succ t ih =>
    intro m h
    simp only [periodicMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih m h
    · have hm : m % p = (m - p * 2 ^ t) % p := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        exact Nat.add_mul_mod_self_left _ _ _
      exact hm ▸ ih _ h

private lemma not_property_of_residue {n p e : ℕ}
    (hp : 1 < p) (he : 0 < e) (hl : 2 ^ e + p < n)
    (hmod : n % p = 2 ^ e % p) : ¬ Erdos1142Prop n := by
  intro h
  have hprime := h.2 e he (by omega)
  have hdvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h <;> omega

private lemma coveringMask_sound {a b top start m : ℕ} {rules : List (ℕ × ℕ)}
    (hstart : start ≤ a+b*m)
    (hrules : ∀ r ∈ rules, 1 < r.1 ∧ 2 ^ r.2 + r.1 < start)
    (hbit : (coveringMask a b top rules).testBit m = true) :
    ¬ Erdos1142Prop (a+b*m) := by
  induction rules with
  | nil => simp [coveringMask] at hbit
  | cons rule rules ih =>
    obtain ⟨p, k⟩ := rule
    change (periodicMask p (residueMask a b p k) (top.log2 + 1 - p.log2) |||
      coveringMask a b top rules).testBit m = true at hbit
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h | h
    · have hm := periodicMask_sound p (residueMask a b p k) (fun r hr =>
        List.mem_range.mp (List.mem_filter.mp (indexMask_sound hr)).1) _ _ h
      have hres := (List.mem_filter.mp (indexMask_sound hm)).2
      obtain ⟨i, hi, hres⟩ := List.any_eq_true.mp hres
      obtain ⟨hp, hpk⟩ : 1 < p ∧ 2 ^ k + p < start := hrules (p, k) List.mem_cons_self
      have hpows : (2 : ℕ) ^ (i + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (List.mem_range.mp hi))
      refine not_property_of_residue hp (Nat.succ_pos i) (by omega) ?_
      have hmod : m % p ≡ m [MOD p] := Nat.mod_mod m p
      have hmd := (hmod.mul_left b).add_left a
      exact hmd.symm.trans (beq_iff_eq.mp hres)
    · exact ih (fun r hr => hrules r (List.mem_cons_of_mem _ hr)) h

private lemma allCovered_sound {mask lo hi m : ℕ} (h : allCovered mask lo hi)
    (hlo : lo ≤ m) (hhi : m ≤ hi) : mask.testBit m = true := by
  unfold allCovered at h
  have h' := congrArg (fun x => x.testBit (m - lo)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one] at h'
  have hm : m - lo < hi + 1 - lo := by omega
  simpa only [hm, decide_true, Bool.and_true, Nat.add_sub_of_le hlo] using h'

private lemma criticalPrime_dvd {n p : ℕ} (h : Erdos1142Prop n) (hp : 1 < p)
    (hbound : 2 ^ (p - 1) + p < n)
    (hcover : (List.range p).all (fun r => r == 0 ||
      (List.range (p - 1)).any (fun e => r == 2 ^ (e + 1) % p)) = true) : p ∣ n := by
  by_contra hndvd
  have hnmod : n % p ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
  have hzero : (n % p == 0) = false := by simp [hnmod]
  have hres := List.all_eq_true.mp hcover (n % p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [hzero, Bool.false_or] at hres
  obtain ⟨e, he, hres⟩ := List.any_eq_true.mp hres
  have hpow : (2 : ℕ) ^ (e + 1) ≤ 2 ^ (p - 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (List.mem_range.mp he))
  exact not_property_of_residue hp (Nat.succ_pos e) (by omega) (beq_iff_eq.mp hres) h


private def rules_30 : List (ℕ × ℕ) := [(101,77),(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(181,77),(191,77)]
private theorem cover_30 : allCovered (coveringMask 152246845322255557651635 92772920070955410 4874440 rules_30) 0 4874440 := by decide +kernel
private theorem class_30 {n m : ℕ} (repr : n=82154332833918345+92772920070955410*m) (lb : 152246817378604933869886≤n) (ub : n≤604462909807314587353171) (h : Erdos1142Prop n) : False := by
  let j := m-1641069
  have low : 1641069 ≤ m := by omega
  have val : n=152246845322255557651635+92772920070955410*j := by dsimp only [j]; omega
  have hj : j≤4874440 := by dsimp only [j]; omega
  have good : rules_30.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_30) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_30 (Nat.zero_le j) hj) h

private def rules_29 : List (ℕ × ℕ) := [(101,77),(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3)]
private theorem cover_29 : allCovered (coveringMask 152246827438319158431315 92772920070955410 1616685 rules_29) 0 1616685 := by decide +kernel
private theorem class_29 {n m : ℕ} (repr : n=64270396434698025+92772920070955410*m) (lb : 152246817378604933869886≤n) (ub : n≤302231454903657293676627) (h : Erdos1142Prop n) : False := by
  let j := m-1641069
  have low : 1641069 ≤ m := by omega
  have val : n=152246827438319158431315+92772920070955410*j := by dsimp only [j]; omega
  have hj : j≤1616685 := by dsimp only [j]; omega
  have good : rules_29.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_29) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_29 (Nat.zero_le j) hj) h

private def rules_28 : List (ℕ × ℕ) := [(101,77),(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(197,77),(211,77),(229,76)]
private theorem cover_28 : allCovered (coveringMask 152246910151525004825295 92772920070955410 50483011 rules_28) 0 50483011 := by decide +kernel
private theorem class_28 {n m : ℕ} (repr : n=54210682210136595+92772920070955410*m) (lb : 152246817378604933869886≤n) (ub : n≤4835703278458516698824787) (h : Erdos1142Prop n) : False := by
  let j := m-1641070
  have low : 1641070 ≤ m := by omega
  have val : n=152246910151525004825295+92772920070955410*j := by dsimp only [j]; omega
  have hj : j≤50483011 := by dsimp only [j]; omega
  have good : rules_28.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_28) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_28 (Nat.zero_le j) hj) h

private def rules_27 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(197,77),(199,77),(229,76)]
private theorem cover_27 : allCovered (coveringMask 152253953069228222777565 9370064927166496410 2048071 rules_27) 0 2048071 := by decide +kernel
private theorem class_27 {n m : ℕ} (repr : n=9138132626989107885+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152253953069228222777565+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_27.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_27) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_27 (Nat.zero_le j) hj) h

private def rules_26 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(197,77)]
private theorem cover_26 : allCovered (coveringMask 152253396431707797045105 9370064927166496410 2048071 rules_26) 0 2048071 := by decide +kernel
private theorem class_26 {n m : ℕ} (repr : n=8581495106563375425+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152253396431707797045105+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_26.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_26) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_26 (Nat.zero_le j) hj) h

private def rules_25 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(191,77),(193,77),(197,77)]
private theorem cover_25 : allCovered (coveringMask 152252561475427158446415 9370064927166496410 2048071 rules_25) 0 2048071 := by decide +kernel
private theorem class_25 {n m : ℕ} (repr : n=7746538825924776735+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152252561475427158446415+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_25.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_25) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_25 (Nat.zero_le j) hj) h

private def rules_24 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(197,77),(211,77)]
private theorem cover_24 : allCovered (coveringMask 152252375929587016535595 9370064927166496410 2048071 rules_24) 0 2048071 := by decide +kernel
private theorem class_24 {n m : ℕ} (repr : n=7560992985782865915+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152252375929587016535595+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_24.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_24) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_24 (Nat.zero_le j) hj) h

private def rules_23 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(193,77)]
private theorem cover_23 : allCovered (coveringMask 152251912064986661758545 9370064927166496410 499831 rules_23) 0 499831 := by decide +kernel
private theorem class_23 {n m : ℕ} (repr : n=7097128385428088865+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤4835703278458516698824805) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152251912064986661758545+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤499831 := by dsimp only [j]; omega
  have good : rules_23.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_23) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_23 (Nat.zero_le j) hj) h

private def rules_22 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(199,77),(229,76)]
private theorem cover_22 : allCovered (coveringMask 152251726519146519847725 9370064927166496410 2048071 rules_22) 0 2048071 := by decide +kernel
private theorem class_22 {n m : ℕ} (repr : n=6911582545286178045+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152251726519146519847725+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_22.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_22) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_22 (Nat.zero_le j) hj) h

private def rules_21 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77)]
private theorem cover_21 : allCovered (coveringMask 152251448200386306981495 9370064927166496410 2048071 rules_21) 0 2048071 := by decide +kernel
private theorem class_21 {n m : ℕ} (repr : n=6633263785073311815+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152251448200386306981495+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_21.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_21) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_21 (Nat.zero_le j) hj) h

private def rules_20 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(7,3),(181,77)]
private theorem cover_20 : allCovered (coveringMask 152250706017025739338215 9370064927166496410 241791 rules_20) 0 241791 := by decide +kernel
private theorem class_20 {n m : ℕ} (repr : n=5891080424505668535+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤2417851639229258349412453) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152250706017025739338215+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤241791 := by dsimp only [j]; omega
  have good : rules_20.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_20) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_20 (Nat.zero_le j) hj) h

private def rules_19 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(199,77)]
private theorem cover_19 : allCovered (coveringMask 152250613244105668382805 9370064927166496410 2048071 rules_19) 0 2048071 := by decide +kernel
private theorem class_19 {n m : ℕ} (repr : n=5798307504434713125+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152250613244105668382805+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_19.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_19) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_19 (Nat.zero_le j) hj) h

private def rules_18 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(199,77)]
private theorem cover_18 : allCovered (coveringMask 152250056606585242650345 9370064927166496410 2048071 rules_18) 0 2048071 := by decide +kernel
private theorem class_18 {n m : ℕ} (repr : n=5241669984008980665+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152250056606585242650345+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_18.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_18) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_18 (Nat.zero_le j) hj) h

private def rules_17 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(197,77)]
private theorem cover_17 : allCovered (coveringMask 152249778287825029784115 9370064927166496410 2048071 rules_17) 0 2048071 := by decide +kernel
private theorem class_17 {n m : ℕ} (repr : n=4963351223796114435+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152249778287825029784115+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_17.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_17) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_17 (Nat.zero_le j) hj) h

private def rules_16 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(193,77),(109,36)]
private theorem cover_16 : allCovered (coveringMask 152249499969064816917885 9370064927166496410 2048071 rules_16) 0 2048071 := by decide +kernel
private theorem class_16 {n m : ℕ} (repr : n=4685032463583248205+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152249499969064816917885+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_16.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_16) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_16 (Nat.zero_le j) hj) h

private def rules_15 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(229,76)]
private theorem cover_15 : allCovered (coveringMask 152249036104464462140835 9370064927166496410 2048071 rules_15) 0 2048071 := by decide +kernel
private theorem class_15 {n m : ℕ} (repr : n=4221167863228471155+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152249036104464462140835+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_15.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_15) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_15 (Nat.zero_le j) hj) h

private def rules_14 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(191,77),(193,77),(283,77)]
private theorem cover_14 : allCovered (coveringMask 152248572239864107363785 9370064927166496410 2048071 rules_14) 0 2048071 := by decide +kernel
private theorem class_14 {n m : ℕ} (repr : n=3757303262873694105+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152248572239864107363785+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_14.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_14) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_14 (Nat.zero_le j) hj) h

private def rules_13 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(163,77)]
private theorem cover_13 : allCovered (coveringMask 152248479466944036408375 9370064927166496410 16006 rules_13) 0 16006 := by decide +kernel
private theorem class_13 {n m : ℕ} (repr : n=3664530342802738695+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤302231454903657293676645) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152248479466944036408375+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤16006 := by dsimp only [j]; omega
  have good : rules_13.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_13) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_13 (Nat.zero_le j) hj) h

private def rules_12 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(197,77)]
private theorem cover_12 : allCovered (coveringMask 152247922829423610675915 9370064927166496410 2048071 rules_12) 0 2048071 := by decide +kernel
private theorem class_12 {n m : ℕ} (repr : n=3107892822377006235+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152247922829423610675915+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_12.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_12) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_12 (Nat.zero_le j) hj) h

private def rules_11 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(239,77)]
private theorem cover_11 : allCovered (coveringMask 152247644510663397809685 9370064927166496410 2048071 rules_11) 0 2048071 := by decide +kernel
private theorem class_11 {n m : ℕ} (repr : n=2829574062164140005+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152247644510663397809685+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048071 := by dsimp only [j]; omega
  have good : rules_11.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_11) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_11 (Nat.zero_le j) hj) h

private def rules_10 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(173,77)]
private theorem cover_10 : allCovered (coveringMask 152247458964823255898865 9370064927166496410 48261 rules_10) 0 48261 := by decide +kernel
private theorem class_10 {n m : ℕ} (repr : n=2644028222022229185+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤604462909807314587353189) (h : Erdos1142Prop n) : False := by
  let j := m-16248
  have low : 16248 ≤ m := by omega
  have val : n=152247458964823255898865+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤48261 := by dsimp only [j]; omega
  have good : rules_10.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_10) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_10 (Nat.zero_le j) hj) h

private def rules_9 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(191,77)]
private theorem cover_9 : allCovered (coveringMask 152255715754709570930355 9370064927166496410 2048070 rules_9) 0 2048070 := by decide +kernel
private theorem class_9 {n m : ℕ} (repr : n=1530753181170764265+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16249
  have low : 16249 ≤ m := by omega
  have val : n=152255715754709570930355+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048070 := by dsimp only [j]; omega
  have good : rules_9.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_9) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_9 (Nat.zero_le j) hj) h

private def rules_8 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(193,77),(199,77),(157,52)]
private theorem cover_8 : allCovered (coveringMask 152255622981789499974945 9370064927166496410 2048070 rules_8) 0 2048070 := by decide +kernel
private theorem class_8 {n m : ℕ} (repr : n=1437980261099808855+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16249
  have low : 16249 ≤ m := by omega
  have val : n=152255622981789499974945+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048070 := by dsimp only [j]; omega
  have good : rules_8.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_8) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_8 (Nat.zero_le j) hj) h

private def rules_7 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(197,77),(157,52)]
private theorem cover_7 : allCovered (coveringMask 152255251890109216153305 9370064927166496410 2048070 rules_7) 0 2048070 := by decide +kernel
private theorem class_7 {n m : ℕ} (repr : n=1066888580815987215+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16249
  have low : 16249 ≤ m := by omega
  have val : n=152255251890109216153305+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048070 := by dsimp only [j]; omega
  have good : rules_7.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_7) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_7 (Nat.zero_le j) hj) h

private def rules_6 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(197,77),(227,77)]
private theorem cover_6 : allCovered (coveringMask 152255159117189145197895 9370064927166496410 2048070 rules_6) 0 2048070 := by decide +kernel
private theorem class_6 {n m : ℕ} (repr : n=974115660745031805+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let j := m-16249
  have low : 16249 ≤ m := by omega
  have val : n=152255159117189145197895+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤2048070 := by dsimp only [j]; omega
  have good : rules_6.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_6) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_6 (Nat.zero_le j) hj) h

private def rules_5 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(173,77),(179,77)]
private theorem cover_5 : allCovered (coveringMask 152254788025508861376255 9370064927166496410 112770 rules_5) 0 112770 := by decide +kernel
private theorem class_5 {n m : ℕ} (repr : n=603023980461210165+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤1208925819614629174706277) (h : Erdos1142Prop n) : False := by
  let j := m-16249
  have low : 16249 ≤ m := by omega
  have val : n=152254788025508861376255+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤112770 := by dsimp only [j]; omega
  have good : rules_5.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_5) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_5 (Nat.zero_le j) hj) h

private def rules_4 : List (ℕ × ℕ) := [(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77)]
private theorem cover_4 : allCovered (coveringMask 152254324160908506599205 9370064927166496410 1015911 rules_4) 0 1015911 := by decide +kernel
private theorem class_4 {n m : ℕ} (repr : n=139159380106433115+9370064927166496410*m) (lb : 152246817378604933869886≤n) (ub : n≤9671406556917033397649509) (h : Erdos1142Prop n) : False := by
  let j := m-16249
  have low : 16249 ≤ m := by omega
  have val : n=152254324160908506599205+9370064927166496410*j := by dsimp only [j]; omega
  have hj : j≤1015911 := by dsimp only [j]; omega
  have good : rules_4.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_4) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_4 (Nat.zero_le j) hj) h

private theorem table_3 : ∀ z : Fin 101, z.val∈([1,6,10,11,15,16,28,30,33,39,40,45,50,53,56,62,63,71,74,76,81,83,92,98] : List ℕ) ∨
    ∃ j : Fin 78, 0<j.val ∧ (46386460035477705+92772920070955410*z.val)%101=2^j.val%101 := by decide +kernel
private theorem class_3 {n m : ℕ} (repr : n=46386460035477705+92772920070955410*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let z : Fin 101 := ⟨m%101, Nat.mod_lt _ (by decide)⟩
  have cg : n ≡ 46386460035477705+92772920070955410*z.val [MOD 101] := by
    rw [repr]
    exact ((Nat.mod_modEq m 101).symm.mul_left 92772920070955410).add_left 46386460035477705
  obtain rm|⟨j,jp,hit⟩ := table_3 z
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at rm
    rcases rm with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz
    · have modz : m%101=1 := hz
      have rep : n=139159380106433115+9370064927166496410*(m/101) := by omega
      have cap : n≤9671406556917033397649509 := by
        by_contra! large
        have hit : (46386460035477705+92772920070955410*z.val)%101=2^83%101 := by rw [hz]; decide
        exact not_property_of_residue (p:=101) (e:=83) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_4 rep lb cap h
    · have modz : m%101=6 := hz
      have rep : n=603023980461210165+9370064927166496410*(m/101) := by omega
      have cap : n≤1208925819614629174706277 := by
        by_contra! large
        have hit : (46386460035477705+92772920070955410*z.val)%101=2^80%101 := by rw [hz]; decide
        exact not_property_of_residue (p:=101) (e:=80) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_5 rep lb cap h
    · have modz : m%101=10 := hz
      have rep : n=974115660745031805+9370064927166496410*(m/101) := by omega
      exact class_6 rep lb ub h
    · have modz : m%101=11 := hz
      have rep : n=1066888580815987215+9370064927166496410*(m/101) := by omega
      exact class_7 rep lb ub h
    · have modz : m%101=15 := hz
      have rep : n=1437980261099808855+9370064927166496410*(m/101) := by omega
      exact class_8 rep lb ub h
    · have modz : m%101=16 := hz
      have rep : n=1530753181170764265+9370064927166496410*(m/101) := by omega
      exact class_9 rep lb ub h
    · have modz : m%101=28 := hz
      have rep : n=2644028222022229185+9370064927166496410*(m/101) := by omega
      have cap : n≤604462909807314587353189 := by
        by_contra! large
        have hit : (46386460035477705+92772920070955410*z.val)%101=2^79%101 := by rw [hz]; decide
        exact not_property_of_residue (p:=101) (e:=79) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_10 rep lb cap h
    · have modz : m%101=30 := hz
      have rep : n=2829574062164140005+9370064927166496410*(m/101) := by omega
      exact class_11 rep lb ub h
    · have modz : m%101=33 := hz
      have rep : n=3107892822377006235+9370064927166496410*(m/101) := by omega
      exact class_12 rep lb ub h
    · have modz : m%101=39 := hz
      have rep : n=3664530342802738695+9370064927166496410*(m/101) := by omega
      have cap : n≤302231454903657293676645 := by
        by_contra! large
        have hit : (46386460035477705+92772920070955410*z.val)%101=2^78%101 := by rw [hz]; decide
        exact not_property_of_residue (p:=101) (e:=78) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_13 rep lb cap h
    · have modz : m%101=40 := hz
      have rep : n=3757303262873694105+9370064927166496410*(m/101) := by omega
      exact class_14 rep lb ub h
    · have modz : m%101=45 := hz
      have rep : n=4221167863228471155+9370064927166496410*(m/101) := by omega
      exact class_15 rep lb ub h
    · have modz : m%101=50 := hz
      have rep : n=4685032463583248205+9370064927166496410*(m/101) := by omega
      exact class_16 rep lb ub h
    · have modz : m%101=53 := hz
      have rep : n=4963351223796114435+9370064927166496410*(m/101) := by omega
      exact class_17 rep lb ub h
    · have modz : m%101=56 := hz
      have rep : n=5241669984008980665+9370064927166496410*(m/101) := by omega
      exact class_18 rep lb ub h
    · have modz : m%101=62 := hz
      have rep : n=5798307504434713125+9370064927166496410*(m/101) := by omega
      exact class_19 rep lb ub h
    · have modz : m%101=63 := hz
      have rep : n=5891080424505668535+9370064927166496410*(m/101) := by omega
      have cap : n≤2417851639229258349412453 := by
        by_contra! large
        have hit : (46386460035477705+92772920070955410*z.val)%101=2^81%101 := by rw [hz]; decide
        exact not_property_of_residue (p:=101) (e:=81) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_20 rep lb cap h
    · have modz : m%101=71 := hz
      have rep : n=6633263785073311815+9370064927166496410*(m/101) := by omega
      exact class_21 rep lb ub h
    · have modz : m%101=74 := hz
      have rep : n=6911582545286178045+9370064927166496410*(m/101) := by omega
      exact class_22 rep lb ub h
    · have modz : m%101=76 := hz
      have rep : n=7097128385428088865+9370064927166496410*(m/101) := by omega
      have cap : n≤4835703278458516698824805 := by
        by_contra! large
        have hit : (46386460035477705+92772920070955410*z.val)%101=2^82%101 := by rw [hz]; decide
        exact not_property_of_residue (p:=101) (e:=82) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_23 rep lb cap h
    · have modz : m%101=81 := hz
      have rep : n=7560992985782865915+9370064927166496410*(m/101) := by omega
      exact class_24 rep lb ub h
    · have modz : m%101=83 := hz
      have rep : n=7746538825924776735+9370064927166496410*(m/101) := by omega
      exact class_25 rep lb ub h
    · have modz : m%101=92 := hz
      have rep : n=8581495106563375425+9370064927166496410*(m/101) := by omega
      exact class_26 rep lb ub h
    · have modz : m%101=98 := hz
      have rep : n=9138132626989107885+9370064927166496410*(m/101) := by omega
      exact class_27 rep lb ub h
  · have small := Nat.pow_le_pow_right (by decide : 1≤2) (show j.val≤77 from Nat.le_of_lt_succ j.isLt)
    have cut : (2:ℕ)^77+101<152246817378604933869886 := by decide
    exact not_property_of_residue (p:=101) (e:=j.val) (by decide) jp (by omega) (cg.trans hit) h

private def rules_2 : List (ℕ × ℕ) := [(101,77),(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(239,77)]
private theorem cover_2 : allCovered (coveringMask 152246881090128356092275 92772920070955410 11389950 rules_2) 0 11389950 := by decide +kernel
private theorem class_2 {n m : ℕ} (repr : n=25149285561403575+92772920070955410*m) (lb : 152246817378604933869886≤n) (ub : n≤1208925819614629174706259) (h : Erdos1142Prop n) : False := by
  let j := m-1641070
  have low : 1641070 ≤ m := by omega
  have val : n=152246881090128356092275+92772920070955410*j := by dsimp only [j]; omega
  have hj : j≤11389950 := by dsimp only [j]; omega
  have good : rules_2.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_2) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_2 (Nat.zero_le j) hj) h

private def rules_1 : List (ℕ × ℕ) := [(101,77),(107,77),(131,77),(139,77),(149,77),(137,68),(103,51),(97,48),(79,39),(71,35),(47,23),(41,20),(23,11),(163,77),(17,8),(167,77),(173,77),(179,77),(7,3),(181,77),(191,77),(193,77),(197,77),(199,77)]
private theorem cover_1 : allCovered (coveringMask 152246859852953882018145 92772920070955410 24420970 rules_1) 0 24420970 := by decide +kernel
private theorem class_1 {n m : ℕ} (repr : n=3912111087329445+92772920070955410*m) (lb : 152246817378604933869886≤n) (ub : n≤2417851639229258349412435) (h : Erdos1142Prop n) : False := by
  let j := m-1641070
  have low : 1641070 ≤ m := by omega
  have val : n=152246859852953882018145+92772920070955410*j := by dsimp only [j]; omega
  have hj : j≤24420970 := by dsimp only [j]; omega
  have good : rules_1.all (fun t => decide (1<t.1 ∧ 2^t.2+t.1<152246817378604933869886))=true := by decide +kernel
  have hr (t) (ht : t∈rules_1) : 1<t.1 ∧ 2^t.2+t.1<152246817378604933869886 := of_decide_eq_true (List.all_eq_true.mp good t ht)
  rw [val] at lb h
  exact coveringMask_sound lb hr (allCovered_sound cover_1 (Nat.zero_le j) hj) h

private theorem table_0 : ∀ z : Fin 83, z.val∈([3,22,41,48,57,73] : List ℕ) ∨
    ∃ j : Fin 78, 0<j.val ∧ (558873012475635+1117746024951270*z.val)%83=2^j.val%83 := by decide +kernel
private theorem class_0 {n m : ℕ} (repr : n=558873012475635+1117746024951270*m) (lb : 152246817378604933869886≤n) (ub : n≤19342813113834066795298816) (h : Erdos1142Prop n) : False := by
  let z : Fin 83 := ⟨m%83, Nat.mod_lt _ (by decide)⟩
  have cg : n ≡ 558873012475635+1117746024951270*z.val [MOD 83] := by
    rw [repr]
    exact ((Nat.mod_modEq m 83).symm.mul_left 1117746024951270).add_left 558873012475635
  obtain rm|⟨j,jp,hit⟩ := table_0 z
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at rm
    rcases rm with hz|hz|hz|hz|hz|hz
    · have modz : m%83=3 := hz
      have rep : n=3912111087329445+92772920070955410*(m/83) := by omega
      have cap : n≤2417851639229258349412435 := by
        by_contra! large
        have hit : (558873012475635+1117746024951270*z.val)%83=2^81%83 := by rw [hz]; decide
        exact not_property_of_residue (p:=83) (e:=81) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_1 rep lb cap h
    · have modz : m%83=22 := hz
      have rep : n=25149285561403575+92772920070955410*(m/83) := by omega
      have cap : n≤1208925819614629174706259 := by
        by_contra! large
        have hit : (558873012475635+1117746024951270*z.val)%83=2^80%83 := by rw [hz]; decide
        exact not_property_of_residue (p:=83) (e:=80) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_2 rep lb cap h
    · have modz : m%83=41 := hz
      have rep : n=46386460035477705+92772920070955410*(m/83) := by omega
      exact class_3 rep lb ub h
    · have modz : m%83=48 := hz
      have rep : n=54210682210136595+92772920070955410*(m/83) := by omega
      have cap : n≤4835703278458516698824787 := by
        by_contra! large
        have hit : (558873012475635+1117746024951270*z.val)%83=2^82%83 := by rw [hz]; decide
        exact not_property_of_residue (p:=83) (e:=82) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_28 rep lb cap h
    · have modz : m%83=57 := hz
      have rep : n=64270396434698025+92772920070955410*(m/83) := by omega
      have cap : n≤302231454903657293676627 := by
        by_contra! large
        have hit : (558873012475635+1117746024951270*z.val)%83=2^78%83 := by rw [hz]; decide
        exact not_property_of_residue (p:=83) (e:=78) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_29 rep lb cap h
    · have modz : m%83=73 := hz
      have rep : n=82154332833918345+92772920070955410*(m/83) := by omega
      have cap : n≤604462909807314587353171 := by
        by_contra! large
        have hit : (558873012475635+1117746024951270*z.val)%83=2^79%83 := by rw [hz]; decide
        exact not_property_of_residue (p:=83) (e:=79) (by decide) (by decide) (by exact large) (cg.trans hit) h
      exact class_30 rep lb cap h
  · have small := Nat.pow_le_pow_right (by decide : 1≤2) (show j.val≤77 from Nat.le_of_lt_succ j.isLt)
    have cut : (2:ℕ)^77+83<152246817378604933869886 := by decide
    exact not_property_of_residue (p:=83) (e:=j.val) (by decide) jp (by omega) (cg.trans hit) h

private theorem forced_3 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 3∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem forced_5 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 5∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_15 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 15∣n :=
  (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (forced_3 lower h) (forced_5 lower h)
private theorem forced_11 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 11∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_165 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 165∣n :=
  (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd (product_15 lower h) (forced_11 lower h)
private theorem forced_13 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 13∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_2145 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 2145∣n :=
  (by decide : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd (product_165 lower h) (forced_13 lower h)
private theorem forced_19 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 19∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_40755 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 40755∣n :=
  (by decide : Nat.Coprime 2145 19).mul_dvd_of_dvd_of_dvd (product_2145 lower h) (forced_19 lower h)
private theorem forced_29 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 29∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_1181895 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 1181895∣n :=
  (by decide : Nat.Coprime 40755 29).mul_dvd_of_dvd_of_dvd (product_40755 lower h) (forced_29 lower h)
private theorem forced_37 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 37∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_43730115 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 43730115∣n :=
  (by decide : Nat.Coprime 1181895 37).mul_dvd_of_dvd_of_dvd (product_1181895 lower h) (forced_37 lower h)
private theorem forced_53 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 53∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_2317696095 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 2317696095∣n :=
  (by decide : Nat.Coprime 43730115 53).mul_dvd_of_dvd_of_dvd (product_43730115 lower h) (forced_53 lower h)
private theorem forced_59 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 59∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_136744069605 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 136744069605∣n :=
  (by decide : Nat.Coprime 2317696095 59).mul_dvd_of_dvd_of_dvd (product_2317696095 lower h) (forced_59 lower h)
private theorem forced_61 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 61∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_8341388245905 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 8341388245905∣n :=
  (by decide : Nat.Coprime 136744069605 61).mul_dvd_of_dvd_of_dvd (product_136744069605 lower h) (forced_61 lower h)
private theorem forced_67 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 67∣n :=
  criticalPrime_dvd h (by decide) (lt_of_lt_of_le (by decide) lower) (by decide +kernel)
private theorem product_558873012475635 {n : ℕ} (lower : 152246817378604933869886≤n) (h : Erdos1142Prop n) : 558873012475635∣n :=
  (by decide : Nat.Coprime 8341388245905 67).mul_dvd_of_dvd_of_dvd (product_8341388245905 lower h) (forced_67 lower h)

/-- There are no further solutions through 2^84. -/
theorem verified_range_2pow84 {n : ℕ} (large : 105<n) (top : n≤2^84) (h : Erdos1142Prop n) : False := by
  by_cases hist : n≤152246817378604933869885
  · exact OMA.uchiyama_yorinaga_range large hist h
  have lower : 152246817378604933869886≤n := by omega
  have nth : 2^1<n := lt_of_lt_of_le (by decide) lower
  have pr := h.2 1 (by decide) nth
  change (n-2).Prime at pr
  have parity := (Nat.Prime.mod_two_eq_one_iff_ne_two pr).2 (by omega)
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨v,hv⟩ := product_558873012475635 lower h
  have vo : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
  obtain ⟨m,hm⟩ := vo
  have repr : n=558873012475635+1117746024951270*m := by rw [hv,hm]; ring
  exact class_0 repr lower top h
end OMA.Affine1142
#print axioms OMA.Affine1142.verified_range_2pow84
