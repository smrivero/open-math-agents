import OMAEightFastTables
import FormalConjectures.ErdosProblems.«1142»
/-! Eight-one sieve and its arithmetic consequences. -/
namespace OMA.Eight1142
open Erdos1142

def phases (t : ℕ) (xs : List ℕ) := xs.map (· % t)

def normal (t : ℕ) (xs : List ℕ) := (phases t xs).insertionSort (·≤·)

private theorem digits_sum (xs : List ℕ) : digits xs = (xs.map (fun e => 2^e)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [digits,ih]

private theorem digits_perm {xs ys : List ℕ} (h : xs.Perm ys) : digits xs=digits ys := by
  rw [digits_sum,digits_sum]
  exact (h.map _).sum_eq

private theorem reduced_power {t p : ℕ} (per : 2^t ≡ 1 [MOD p]) (e : ℕ) :
    2^e ≡ 2^(e%t) [MOD p] := by
  have split : 2^e=2^(e%t)*(2^t)^(e/t) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [split]
  simpa only [one_pow,mul_one] using (per.pow (e/t)).mul_left (2^(e%t))

private theorem reduced_digits {t p : ℕ} (per : 2^t ≡ 1 [MOD p]) (xs : List ℕ) :
    digits xs ≡ digits (phases t xs) [MOD p] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (reduced_power per x).add ih

private theorem normalize_perm {xs ys : List ℕ} (h : xs.Perm ys) (t : ℕ) :
    normal t xs = normal t ys := by
  have a := List.perm_insertionSort (·≤·) (phases t xs)
  have b := List.perm_insertionSort (·≤·) (phases t ys)
  exact ((a.trans (h.map _)).trans b.symm).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)

private theorem promote (t q d : ℕ) (ht : 0<t) (hq : 0<q)
    (rules : List (ℕ×ℕ)) (low out : List (List ℕ)) (xs : List ℕ)
    (before : normal t xs ∈ low)
    (checked : ∀ row ∈ low, visit (checkLeaf d rules out) (rowChoices t q row) [] 1 = true)
    (good : admissible d rules (1+digits (phases (t*q) xs))=true) :
    normal (t*q) xs ∈ out := by
  let ys := xs.insertionSort (fun a b : ℕ => a%t≤b%t)
  have same : ys.Perm xs := List.perm_insertionSort _ _
  have aligned : phases t ys = normal t xs := by
    exact List.map_insertionSort _ _ _ _ (fun _ _ _ _ => Iff.rfl)
  have c := checked _ (aligned ▸ before : phases t ys ∈ low)
  have hit := visit_sound (checkLeaf d rules out) (row_actual t q ys ht hq) [] 1 c
  have byPerm : digits (phases (t*q) ys)=digits (phases (t*q) xs) := digits_perm (same.map _)
  have good' : admissible d rules (1+digits (phases (t*q) ys))=true := by rw [byPerm]; exact good
  have result : normal (t*q) ys ∈ out := leaf_member good' hit
  rw [normalize_perm same] at result
  exact result

private theorem proper {n p e : ℕ} (h : Erdos1142Prop n) (hp : 1<p) (he : 0<e)
    (size : 2^e+p<n) (cong : n ≡ 2^e [MOD p]) : False := by
  have pr := h.2 e he (by omega)
  have dv := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq cong)
  rcases pr.eq_one_or_self_of_dvd p dv with ha|ha <;> omega

def covered (t p mask : ℕ) := (List.range p).all fun r =>
  !(mask.testBit r) || (List.range t).any fun j => r == (2^(j+1))%p

private theorem rule_clear {n t p mask : ℕ} (h : Erdos1142Prop n) (hp : 1<p)
    (size : 2^t+p<n) (cv : covered t p mask=true) :
    mask.testBit (n%p)=false := by
  by_contra! non
  have check := List.all_eq_true.mp cv (n%p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp [non] at check
  obtain ⟨j,mj,eq⟩ := check
  have pw : (2:ℕ)^(j+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  exact proper h hp (Nat.succ_pos j) (by omega) eq

private theorem force {n p : ℕ} (h : Erdos1142Prop n) (hp : 1<p)
    (size : 2^(p-1)+p<n) (cv : (List.range p).all (fun r => r==0 ||
      (List.range (p-1)).any (fun j => r == 2^(j+1)%p))=true) : p∣n := by
  by_contra no
  have nz : n%p≠0 := fun z => no (Nat.dvd_of_mod_eq_zero z)
  have check := List.all_eq_true.mp cv (n%p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp [nz] at check
  obtain ⟨j,mj,eq⟩ := check
  have pw : (2:ℕ)^(j+1) ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact proper h hp (Nat.succ_pos j) (by omega) eq

private theorem necessary {n t d : ℕ} {rules : List (ℕ×ℕ)} (h : Erdos1142Prop n)
    (xs : List ℕ) (expansion : n=1+digits xs) (dv : d∣n) (dper : 2^t ≡ 1 [MOD d])
    (rr : ∀ r ∈ rules, 1<r.1 ∧ 2^t+r.1<n ∧ 2^t ≡ 1 [MOD r.1] ∧ covered t r.1 r.2=true) :
    admissible d rules (1+digits (phases t xs))=true := by
  have cg : ∀ p, 2^t ≡ 1 [MOD p] → n ≡ 1+digits (phases t xs) [MOD p] := by
    intro p per
    rw [expansion]
    exact (reduced_digits per xs).add_left 1
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply beq_iff_eq.mpr
    exact Eq.trans (cg d dper).symm (Nat.mod_eq_zero_of_dvd dv)
  · apply List.all_eq_true.mpr
    intro r mr
    obtain ⟨hp,size,per,cv⟩ := rr r mr
    have eq : n%r.1=(1+digits (phases t xs))%r.1 := cg _ per
    simp [←eq,rule_clear h hp size cv]

private theorem normalize_base (out : List (List ℕ)) (d : ℕ) (rules : List (ℕ×ℕ)) (t : ℕ)
    (ht : 0<t) (xs : List ℕ) (len : xs.length=7)
    (checked : increasing (checkLeaf d rules out) t 7 0 [] 1=true)
    (good : admissible d rules (1+digits (phases t xs))=true) : normal t xs∈out := by
  let ys := normal t xs
  have perm : ys.Perm (phases t xs) := List.perm_insertionSort _ _
  have sort : ys.Pairwise (·≤·) := List.pairwise_insertionSort _ _
  have sz : ys.length=7 := by simpa [ys,normal,phases] using len
  have bd : ∀ a ∈ ys, 0≤a ∧ a<t := by
    intro a m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp m)
    exact ⟨Nat.zero_le _,Nat.mod_lt _ ht⟩
  have go := increasing_sound (checkLeaf d rules out) t 0 sort bd [] 1 (sz ▸ checked)
  have ok : admissible d rules (1+digits ys)=true := by rw [digits_perm perm]; exact good
  have been := leaf_member ok go
  change (ys.insertionSort (·≤·)) ∈ out at been
  rwa [sort.insertionSort_eq] at been

private theorem real_digits {n : ℕ} (h : Erdos1142Prop n) (size : 4<n) (wt : n.bitIndices.length=8) :
    let xs := (n/2).bitIndices.map (·+1)
    xs.length=7 ∧ n=1+digits xs := by
  have mod2 : n%2≠0 := fun z => proper (p:=2) (e:=1) h (by decide) (by decide) size z
  have odd : n=2*(n/2)+1 := by omega
  have ex := (congrArg Nat.bitIndices odd).trans (Nat.bitIndices_two_mul_add_one _)
  have sz := congrArg List.length ex
  simp [wt] at sz
  have sum := Nat.sum_map_two_pow_bitIndices n
  rw [ex] at sum
  exact ⟨by simpa using sz,by simpa only [digits_sum,List.map_cons,List.sum_cons,pow_zero] using sum.symm⟩

private theorem forced_3 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 3∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem forced_5 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 5∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem forced_11 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 11∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem forced_13 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 13∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem forced_19 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 19∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem forced_37 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 37∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem forced_61 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 61∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem forced_181 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) : 181∣n :=
  force h (by decide) (lt_of_le_of_lt (by decide) size) (by decide +kernel)

private theorem good12 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) (xs : List ℕ)
    (eq : n=1+digits xs) : admissible 195 rules12 (1+digits (phases 12 xs))=true := by
  have d3 : 3∣n := (by decide : Nat.Coprime 1 3).mul_dvd_of_dvd_of_dvd (one_dvd n) (forced_3 h size)
  have d15 : 15∣n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (d3) (forced_5 h size)
  have d195 : 195∣n := (by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd (d15) (forced_13 h size)
  apply necessary h xs eq d195 (by decide)
  intro pair mem
  simp only [rules12,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact ⟨by decide,lt_of_le_of_lt (by decide) size,by decide,by decide +kernel⟩

private theorem good36 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) (xs : List ℕ)
    (eq : n=1+digits xs) : admissible 137085 rules36 (1+digits (phases 36 xs))=true := by
  have d3 : 3∣n := (by decide : Nat.Coprime 1 3).mul_dvd_of_dvd_of_dvd (one_dvd n) (forced_3 h size)
  have d15 : 15∣n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (d3) (forced_5 h size)
  have d195 : 195∣n := (by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd (d15) (forced_13 h size)
  have d3705 : 3705∣n := (by decide : Nat.Coprime 195 19).mul_dvd_of_dvd_of_dvd (d195) (forced_19 h size)
  have d137085 : 137085∣n := (by decide : Nat.Coprime 3705 37).mul_dvd_of_dvd_of_dvd (d3705) (forced_37 h size)
  apply necessary h xs eq d137085 (by decide)
  intro pair mem
  simp only [rules36,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨by decide,lt_of_le_of_lt (by decide) size,by decide,by decide +kernel⟩
  · exact ⟨by decide,lt_of_le_of_lt (by decide) size,by decide,by decide +kernel⟩
  · exact ⟨by decide,lt_of_le_of_lt (by decide) size,by decide,by decide +kernel⟩

private theorem good180 {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n) (xs : List ℕ)
    (eq : n=1+digits xs) : admissible 16649110335 rules180 (1+digits (phases 180 xs))=true := by
  have d3 : 3∣n := (by decide : Nat.Coprime 1 3).mul_dvd_of_dvd_of_dvd (one_dvd n) (forced_3 h size)
  have d15 : 15∣n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (d3) (forced_5 h size)
  have d165 : 165∣n := (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd (d15) (forced_11 h size)
  have d2145 : 2145∣n := (by decide : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd (d165) (forced_13 h size)
  have d40755 : 40755∣n := (by decide : Nat.Coprime 2145 19).mul_dvd_of_dvd_of_dvd (d2145) (forced_19 h size)
  have d1507935 : 1507935∣n := (by decide : Nat.Coprime 40755 37).mul_dvd_of_dvd_of_dvd (d40755) (forced_37 h size)
  have d91984035 : 91984035∣n := (by decide : Nat.Coprime 1507935 61).mul_dvd_of_dvd_of_dvd (d1507935) (forced_61 h size)
  have d16649110335 : 16649110335∣n := (by decide : Nat.Coprime 91984035 181).mul_dvd_of_dvd_of_dvd (d91984035) (forced_181 h size)
  apply necessary h xs eq d16649110335 (by decide)
  intro pair mem
  simp only [rules180,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨by decide,lt_of_le_of_lt (by decide) size,by decide,by decide +kernel⟩
  · exact ⟨by decide,lt_of_le_of_lt (by decide) size,by decide,by decide +kernel⟩
  · exact ⟨by decide,lt_of_le_of_lt (by decide) size,by decide,by decide +kernel⟩

/-- The seven exponents other than zero, reduced modulo 180 and sorted, have only
62 possible configurations for a sufficiently large solution with eight binary ones. -/
theorem constrained_eight_exponents {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n)
    (wt : n.bitIndices.length=8)  :
    normal 180 ((n/2).bitIndices.map (·+1)) ∈ seeds180 := by
  let xs := (n/2).bitIndices.map (·+1)
  obtain ⟨len,eq⟩ := real_digits h (lt_trans (by decide) size) wt
  have b12 := normalize_base seeds12 195 rules12 12 (by decide) xs len first_check (good12 h size xs eq)
  have b36 := promote 12 3 137085 (by decide) (by decide) rules36 seeds12 seeds36 xs b12 lift36 (good36 h size xs eq)
  exact promote 36 5 16649110335 (by decide) (by decide) rules180 seeds36 seeds180 xs b36 lift180 (good180 h size xs eq)

theorem number_of_configurations : seeds180.length=62 ∧ seeds180.Nodup := by decide +kernel

private theorem row_facts : seeds180.all (fun row =>
    ((1+digits row)%(2^90+1)==0) &&
    ((0::row).all fun e => (0::row).contains ((e+90)%180)) &&
    ((0::row).map (·%20)).eraseDups.length==8) = true := by decide +kernel

/-- Adding 90 modulo 180 permutes the eight phase residues; all eight are distinct modulo 20. -/
theorem eight_opposite_pairs {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n)
    (wt : n.bitIndices.length=8)  :
    let row := 0::normal 180 ((n/2).bitIndices.map (·+1))
    (∀ e∈row, (e+90)%180∈row) ∧ (row.map (·%20)).eraseDups.length=8 := by
  have mem := constrained_eight_exponents h size wt 
  have ok := List.all_eq_true.mp row_facts _ mem
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro e m
    simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ab).2 e m
  · exact beq_iff_eq.mp c

/-- An explicit 91-bit divisor of every sufficiently large eight-one solution. -/
theorem paired_divisor {n : ℕ} (h : Erdos1142Prop n) (size : 2^180+631<n)
    (wt : n.bitIndices.length=8)  : 2^90+1∣n := by
  let xs := (n/2).bitIndices.map (·+1)
  obtain ⟨_,eq⟩ := real_digits h (lt_trans (by decide) size) wt
  have mem := constrained_eight_exponents h size wt 
  have ok := List.all_eq_true.mp row_facts _ mem
  have dz : (1+digits (normal 180 xs))%(2^90+1)=0 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have digitsEq : digits (normal 180 xs)=digits (phases 180 xs) := digits_perm (List.perm_insertionSort _ _)
  rw [digitsEq] at dz
  have cg := (reduced_digits (by decide : 2^180 ≡ 1 [MOD 2^90+1]) xs).add_left 1
  apply Nat.dvd_of_mod_eq_zero
  rw [eq]
  exact Eq.trans cg dz


end OMA.Eight1142
#print axioms OMA.Eight1142.constrained_eight_exponents
#print axioms OMA.Eight1142.number_of_configurations
#print axioms OMA.Eight1142.paired_divisor
