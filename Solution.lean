/-
Copyright 2026 Hong Haomiao (dumbjack)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Nat Filter Topology BigOperators

/-!
Vendored verbatim definitions from `google-deepmind/formal-conjectures`
(Apache-2.0, The Formal Conjectures Authors):
- `FormalConjecturesForMathlib/Data/Set/Density.lean`
- `FormalConjecturesForMathlib/Data/Nat/Full.lean`
- `FormalConjectures/ErdosProblems/942.lean`
-/

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Nat

def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

abbrev Powerful : ℕ → Prop := (2).Full

instance Powerful.decide : ∀ n, Decidable (Powerful n) := by
  intro n
  dsimp [Powerful, Full]
  apply Finset.decidableDforallFinset

end Nat

namespace Erdos942

/--
Let $h(n)$ count the number of powerful integers in $[n^2, (n + 1)^2)$.
-/
def erdos_942.h (n : ℕ) : ℕ := ((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Powerful).card

section DensityProof

/-! ### Section 1: Unique decomposition of powerful numbers as `a ^ 2 * b ^ 3` -/

private lemma powerful_iff_exists_sq_mul_cube {m : ℕ} (hm : 0 < m) :
    Nat.Powerful m ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  constructor
  · intro hpow
    have hge : ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact (Nat.Prime.pow_dvd_iff_le_factorization hpp hm.ne').1 (hpow p hp)
    let b := ∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), p
    let a := ∏ p ∈ m.primeFactors, p ^ (if Odd (m.factorization p) then (m.factorization p - 3) / 2 else m.factorization p / 2)
    have hb_pos : 0 < b := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    have ha_pos : 0 < a := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hb_sqf : Squarefree b := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdiv
      have hmem : p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)) := by
        have hp_dvd : p ∣ b := dvd_of_mul_left_dvd hdiv
        have hpr : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro h; exact absurd h (hp.not_dvd_one)
          | insert a s ha ih =>
            intro h
            rw [Finset.prod_insert ha] at h
            rcases hp.dvd_mul.1 h with hpa | hps
            · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
            · obtain ⟨q, hq, hpq⟩ := ih hps
              exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
        obtain ⟨q, hq, hpq⟩ := hpr _ hp_dvd
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
        rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq]
      have h1 : b.factorization p = 1 := by
        change (∏ q ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), q).factorization p = 1
        rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).ne_zero)]
        rw [Finset.sum_apply']
        rw [Finset.sum_eq_single p]
        · exact hp.factorization_self
        · intro q hq hqp
          have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
          rw [hqpr.factorization]
          simp [hqp]
        · intro h; exact (h hmem).elim
      have h2 : 2 ≤ b.factorization p := by
        exact (Nat.Prime.pow_dvd_iff_le_factorization hp hb_pos.ne').1 (by simpa [pow_two] using hdiv)
      omega
    refine ⟨a, b, ha_pos, hb_pos, hb_sqf, ?_⟩
    have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      have := Nat.prod_factorization_pow_eq_self hm.ne'
      rw [Finsupp.prod] at this
      simpa [Nat.support_factorization] using this.symm
    conv_lhs => rw [hm_eq]
    have hb3 : b ^ 3 = ∏ p ∈ m.primeFactors, p ^ (if Odd (m.factorization p) then 3 else 0) := by
      change (∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), p) ^ 3 = _
      rw [← Finset.prod_pow]
      have := Finset.prod_filter (s := m.primeFactors) (p := fun p => Odd (m.factorization p)) (f := fun p => p ^ 3)
      rw [this]
      refine Finset.prod_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [hb3, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h2p := hge p hp
    rw [← pow_mul, ← pow_add]
    congr 1
    by_cases hodd : Odd (m.factorization p)
    · simp only [hodd, ↓reduceIte]
      rcases hodd with ⟨k, hk⟩
      omega
    · simp only [hodd, ↓reduceIte]
      have hev : Even (m.factorization p) := Nat.not_odd_iff_even.1 hodd
      rcases hev with ⟨k, hk⟩
      omega
  · rintro ⟨a, b, ha, hb, _, rfl⟩ p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
    rcases hpp.dvd_mul.1 hdvd with hpa | hpb
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow hpa) 2) _
    · have : p ^ 2 ∣ b ^ 3 := by
        calc p ^ 2 ∣ p ^ 3 := pow_dvd_pow p (by norm_num)
        _ ∣ b ^ 3 := pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow hpb) 3
      exact dvd_mul_of_dvd_right this _

private lemma sq_mul_cube_inj {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hsq₁ : Squarefree b₁)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hsq₂ : Squarefree b₂)
    (heq : a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hfac : (a₁ ^ 2 * b₁ ^ 3).factorization = (a₂ ^ 2 * b₂ ^ 3).factorization :=
    congrArg Nat.factorization heq
  have hb_eq : b₁ = b₂ := by
    apply Nat.eq_of_factorization_eq hb₁.ne' hb₂.ne'
    intro p
    by_cases hp : p.Prime
    · have hfp := congrArg (fun f => f p) hfac
      simp only [Nat.factorization_mul (pow_ne_zero 2 ha₁.ne') (pow_ne_zero 3 hb₁.ne'),
        Nat.factorization_mul (pow_ne_zero 2 ha₂.ne') (pow_ne_zero 3 hb₂.ne'),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfp
      have h1 : b₁.factorization p ≤ 1 := by
        by_contra! h
        have hd : p * p ∣ b₁ := by
          simpa [pow_two] using (Nat.Prime.pow_dvd_iff_le_factorization hp hb₁.ne').2 h
        exact (Nat.prime_iff.1 hp).not_isUnit (hsq₁ p hd)
      have h2 : b₂.factorization p ≤ 1 := by
        by_contra! h
        have hd : p * p ∣ b₂ := by
          simpa [pow_two] using (Nat.Prime.pow_dvd_iff_le_factorization hp hb₂.ne').2 h
        exact (Nat.prime_iff.1 hp).not_isUnit (hsq₂ p hd)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  refine ⟨?_, hb_eq⟩
  subst hb_eq
  have hsq_eq : a₁ ^ 2 = a₂ ^ 2 := Nat.eq_of_mul_eq_mul_right (pow_pos hb₁ 3) heq
  nlinarith

private lemma a_unique_in_interval {n b a₁ a₂ : ℕ} (hb : 0 < b)
    (h1l : n ^ 2 ≤ a₁ ^ 2 * b ^ 3) (h1u : a₁ ^ 2 * b ^ 3 < (n + 1) ^ 2)
    (h2l : n ^ 2 ≤ a₂ ^ 2 * b ^ 3) (h2u : a₂ ^ 2 * b ^ 3 < (n + 1) ^ 2) :
    a₁ = a₂ := by
  by_contra hne
  wlog hlt : a₁ < a₂ generalizing a₁ a₂
  · exact this h2l h2u h1l h1u (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have ha12 : a₁ + 1 ≤ a₂ := hlt
  have hsq1 : (n : ℝ) ≤ (a₁ : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) := by
    have : ((n : ℝ)) ^ 2 ≤ ((a₁ : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have hb3 : ((b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (b : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg b)]
        norm_num
      rw [mul_pow, hb3]
      exact_mod_cast h1l
    nlinarith [show (0 : ℝ) ≤ (a₁ : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) by positivity]
  have hsq2 : (a₂ : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) < (n : ℝ) + 1 := by
    have : ((a₂ : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < ((n : ℝ) + 1) ^ 2 := by
      have hb3 : ((b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (b : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg b)]
        norm_num
      rw [mul_pow, hb3]
      exact_mod_cast h2u
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ((3 : ℝ) / 2) := by
    exact Real.one_le_rpow (by exact_mod_cast hb) (by norm_num)
  have hstep : (a₁ : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) + 1 ≤ (a₂ : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) := by
    have ha' : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast ha12
    nlinarith
  linarith

private def P_b (b n : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ n ^ 2 ≤ a ^ 2 * b ^ 3 ∧ a ^ 2 * b ^ 3 < (n + 1) ^ 2

private noncomputable instance P_b.decidable (b n : ℕ) : Decidable (P_b b n) :=
  Classical.propDecidable _

private lemma h_eq_card_sqfree {n : ℕ} (hn : 1 ≤ n) :
    erdos_942.h n = ((Finset.Icc 1 ((n + 1) ^ 2)).filter (fun b => Squarefree b ∧ P_b b n)).card := by
  unfold erdos_942.h
  have hex : ∀ m ∈ (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Powerful,
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    have hpos : 0 < m := lt_of_lt_of_le (by positivity : 0 < n ^ 2) hm.1.1
    exact (powerful_iff_exists_sq_mul_cube hpos).1 hm.2
  refine Finset.card_bij
    (fun m hm => (hex m hm).choose_spec.choose)
    ?_ ?_ ?_
  · intro m hm
    have hspec := (hex m hm).choose_spec.choose_spec
    rcases hspec with ⟨ha, hb, hsq, hmeq⟩
    have hmf : (n ^ 2 ≤ m ∧ m < (n + 1) ^ 2) ∧ m.Powerful := by
      simpa [Finset.mem_filter, Finset.mem_Ico] using hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hb_le : (hex m hm).choose_spec.choose ≤ (n + 1) ^ 2 := by
      have hcb : (hex m hm).choose_spec.choose ≤ (hex m hm).choose_spec.choose ^ 3 :=
        Nat.le_self_pow (by norm_num) _
      have hmul : (hex m hm).choose_spec.choose ^ 3 ≤ (hex m hm).choose ^ 2 * (hex m hm).choose_spec.choose ^ 3 :=
        Nat.le_mul_of_pos_left _ (pow_pos ha 2)
      omega
    exact ⟨⟨hb, hb_le⟩, hsq, ⟨(hex m hm).choose, ha, hmeq ▸ hmf.1.1, hmeq ▸ hmf.1.2⟩⟩
  · intro m₁ hm₁ m₂ hm₂ hb_eq
    have hs₁ := (hex m₁ hm₁).choose_spec.choose_spec
    have hs₂ := (hex m₂ hm₂).choose_spec.choose_spec
    have hmf₁ : (n ^ 2 ≤ m₁ ∧ m₁ < (n + 1) ^ 2) ∧ m₁.Powerful := by
      simpa [Finset.mem_filter, Finset.mem_Ico] using hm₁
    have hmf₂ : (n ^ 2 ≤ m₂ ∧ m₂ < (n + 1) ^ 2) ∧ m₂.Powerful := by
      simpa [Finset.mem_filter, Finset.mem_Ico] using hm₂
    have ha_eq : (hex m₁ hm₁).choose = (hex m₂ hm₂).choose :=
      a_unique_in_interval hs₁.2.1
        (hs₁.2.2.2 ▸ hmf₁.1.1) (hs₁.2.2.2 ▸ hmf₁.1.2)
        (hb_eq ▸ hs₂.2.2.2 ▸ hmf₂.1.1) (hb_eq ▸ hs₂.2.2.2 ▸ hmf₂.1.2)
    rw [hs₁.2.2.2, hs₂.2.2.2]
    exact congrArg₂ (fun a b => a ^ 2 * b ^ 3) ha_eq hb_eq
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb.2.2 with ⟨a, ha, hlo, hhi⟩
    let m := a ^ 2 * b ^ 3
    have hm_mem : m ∈ (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Powerful := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hlo, hhi⟩, (powerful_iff_exists_sq_mul_cube ?_).2 ⟨a, b, ha, hb.1.1, hb.2.1, rfl⟩⟩
      exact lt_of_lt_of_le (by positivity : 0 < n ^ 2) hlo
    refine ⟨m, hm_mem, ?_⟩
    have hs := (hex m hm_mem).choose_spec.choose_spec
    exact (sq_mul_cube_inj hs.1 hs.2.1 hs.2.2.1 ha hb.1.1 hb.2.1 hs.2.2.2.symm).2

/-! ### Section 2: Truncated count `h_B`, uniform tail bound, and Markov bound -/

private noncomputable def hB (B n : ℕ) : ℕ :=
  (((Finset.Icc 1 B).filter Squarefree).filter (fun b => P_b b n)).card

private noncomputable def alpha (b : ℕ) : ℝ := ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹

private lemma summable_alpha : Summable alpha := by
  have h : Summable (fun b : ℕ => ((b : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)
  exact h

private lemma alpha_nonneg (b : ℕ) : 0 ≤ alpha b := by
  unfold alpha
  exact inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg b) _)

private lemma card_Pb_lt_le (b N : ℕ) (hb : 0 < b) :
    ((Finset.Ico 1 N).filter (fun n => P_b b n)).card ≤
      Nat.floor ((N : ℝ) * alpha b) := by
  let S := (Finset.Ico 1 N).filter (fun n => P_b b n)
  let T := Finset.Icc 1 (Nat.floor ((N : ℝ) * alpha b))
  have hcardT : T.card = Nat.floor ((N : ℝ) * alpha b) := by simp [T]
  rw [← hcardT]
  have hex : ∀ n ∈ S, ∃ a : ℕ, 0 < a ∧ n ^ 2 ≤ a ^ 2 * b ^ 3 ∧ a ^ 2 * b ^ 3 < (n + 1) ^ 2 :=
    fun n hn => (Finset.mem_filter.1 hn).2
  refine Finset.card_le_card_of_injOn
    (fun n => if hn : n ∈ S then (hex n hn).choose else 0) ?_ ?_
  · intro n hn
    have hns : n ∈ S := hn
    simp only [Finset.mem_coe, T, Finset.mem_Icc, hns, ↓reduceDIte]
    have hs := (hex n hn).choose_spec
    have hnN : n + 1 ≤ N := (Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1).2
    refine ⟨hs.1, Nat.le_floor ?_⟩
    have hbpos : (0 : ℝ) < (b : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by exact_mod_cast hb) _
    have hmul : ((hex n hn).choose : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) < (N : ℝ) := by
      have hsq : (((hex n hn).choose : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < (N : ℝ) ^ 2 := by
        have hb3 : ((b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (b : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg b)]
          norm_num
        rw [mul_pow, hb3]
        have : (hex n hn).choose ^ 2 * b ^ 3 < N ^ 2 :=
          lt_of_lt_of_le hs.2.2 (Nat.pow_le_pow_left hnN 2)
        exact_mod_cast this
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    have : ((hex n hn).choose : ℝ) < (N : ℝ) / (b : ℝ) ^ ((3 : ℝ) / 2) :=
      (lt_div_iff₀ hbpos).2 hmul
    simpa [alpha, div_eq_mul_inv] using this.le
  · intro n₁ hn₁ n₂ hn₂ heq
    have hs1m : n₁ ∈ S := hn₁
    have hs2m : n₂ ∈ S := hn₂
    simp only [hs1m, hs2m, ↓reduceDIte] at heq
    have hs₁ := (hex n₁ hn₁).choose_spec
    have hs₂ := (hex n₂ hn₂).choose_spec
    rw [← heq] at hs₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : (n₁ + 1) ^ 2 ≤ n₂ ^ 2 := Nat.pow_le_pow_left hlt 2
      omega
    · have h2 : (n₂ + 1) ^ 2 ≤ n₁ ^ 2 := Nat.pow_le_pow_left hgt 2
      omega

private lemma card_h_ne_hB_le (B N : ℕ) :
    (((Finset.Ico 1 N).filter (fun n => erdos_942.h n ≠ hB B n)).card : ℝ) ≤
      (N : ℝ) * (∑' b : ℕ, if B < b then alpha b else 0) := by
  have hsub : (Finset.Ico 1 N).filter (fun n => erdos_942.h n ≠ hB B n) ⊆
      ((Finset.Icc (B + 1) (N ^ 2)).biUnion fun b => (Finset.Ico 1 N).filter (fun n => P_b b n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rw [h_eq_card_sqfree hn.1.1] at hn
    rw [Finset.mem_biUnion]
    by_contra hall
    push Not at hall
    apply hn.2
    unfold hB
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hb1, hbN⟩, hsq, hpb⟩
      refine ⟨⟨⟨hb1, ?_⟩, hsq⟩, hpb⟩
      by_contra! hgt
      have hb_le : b ≤ N ^ 2 := by
        rcases hpb with ⟨a, ha, _, hhi⟩
        have hb3 : b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
        have hmul : b ^ 3 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos ha 2)
        have hN2 : (n + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hn.1.2 2
        omega
      exact hall b (Finset.mem_Icc.2 ⟨hgt, hb_le⟩) (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 hn.1, hpb⟩)
    · rintro ⟨⟨⟨hb1, hbB⟩, hsq⟩, hpb⟩
      refine ⟨⟨hb1, ?_⟩, hsq, hpb⟩
      rcases hpb with ⟨a, ha, _, hhi⟩
      have hb3 : b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
      have hmul : b ^ 3 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos ha 2)
      omega
  have h1 : (((Finset.Ico 1 N).filter (fun n => erdos_942.h n ≠ hB B n)).card : ℝ) ≤
      ∑ b ∈ Finset.Icc (B + 1) (N ^ 2), (((Finset.Ico 1 N).filter (fun n => P_b b n)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ b ∈ Finset.Icc (B + 1) (N ^ 2), (((Finset.Ico 1 N).filter (fun n => P_b b n)).card : ℝ)
      ≤ ∑ b ∈ Finset.Icc (B + 1) (N ^ 2), (N : ℝ) * alpha b := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hb_pos : 0 < b := lt_of_lt_of_le (Nat.succ_pos B) (Finset.mem_Icc.1 hb).1
        have hfl := card_Pb_lt_le b N hb_pos
        calc (((Finset.Ico 1 N).filter (fun n => P_b b n)).card : ℝ)
            ≤ (Nat.floor ((N : ℝ) * alpha b) : ℝ) := by exact_mod_cast hfl
          _ ≤ (N : ℝ) * alpha b := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (alpha_nonneg b))
    _ = (N : ℝ) * ∑ b ∈ Finset.Icc (B + 1) (N ^ 2), alpha b := (Finset.mul_sum ..).symm
    _ = (N : ℝ) * ∑ b ∈ Finset.Icc (B + 1) (N ^ 2), (if B < b then alpha b else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        have : B < b := by have := (Finset.mem_Icc.1 hb).1; omega
        simp [this]
    _ ≤ (N : ℝ) * ∑' b : ℕ, (if B < b then alpha b else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        refine (summable_alpha.of_nonneg_of_le (fun b => ?_) (fun b => ?_)).sum_le_tsum _ (fun b _ => ?_)
        · split_ifs <;> [exact alpha_nonneg b; exact le_rfl]
        · split_ifs <;> [exact le_rfl; exact alpha_nonneg b]
        · split_ifs <;> [exact alpha_nonneg b; exact le_rfl]

private lemma sum_h_le (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 N, (erdos_942.h n : ℝ)) ≤ (N : ℝ) * (∑' b : ℕ, alpha b) := by
  have hsum : ∑ n ∈ Finset.Ico 1 N, erdos_942.h n ≤
      ∑ b ∈ Finset.Icc 1 (N ^ 2), ((Finset.Ico 1 N).filter (fun n => P_b b n)).card := by
    calc ∑ n ∈ Finset.Ico 1 N, erdos_942.h n
        = ∑ n ∈ Finset.Ico 1 N, ((Finset.Icc 1 ((n + 1) ^ 2)).filter (fun b => Squarefree b ∧ P_b b n)).card := by
            refine Finset.sum_congr rfl fun n hn => h_eq_card_sqfree (Finset.mem_Ico.1 hn).1
      _ ≤ ∑ n ∈ Finset.Ico 1 N, ((Finset.Icc 1 (N ^ 2)).filter (fun b => P_b b n)).card := by
            refine Finset.sum_le_sum fun n hn => Finset.card_le_card ?_
            intro b hb
            rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
            have hN2 : (n + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (Finset.mem_Ico.1 hn).2 2
            exact ⟨⟨hb.1.1, hb.1.2.trans hN2⟩, hb.2.2⟩
      _ = ∑ n ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Icc 1 (N ^ 2), (if P_b b n then 1 else 0) := by
            refine Finset.sum_congr rfl fun n _ => by rw [Finset.card_filter]
      _ = ∑ b ∈ Finset.Icc 1 (N ^ 2), ∑ n ∈ Finset.Ico 1 N, (if P_b b n then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ b ∈ Finset.Icc 1 (N ^ 2), ((Finset.Ico 1 N).filter (fun n => P_b b n)).card := by
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.card_filter]
  calc (∑ n ∈ Finset.Ico 1 N, (erdos_942.h n : ℝ))
      ≤ ∑ b ∈ Finset.Icc 1 (N ^ 2), (((Finset.Ico 1 N).filter (fun n => P_b b n)).card : ℝ) := by
        exact_mod_cast hsum
    _ ≤ ∑ b ∈ Finset.Icc 1 (N ^ 2), (N : ℝ) * alpha b := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hfl := card_Pb_lt_le b N (Finset.mem_Icc.1 hb).1
        exact (by exact_mod_cast hfl : _ ≤ (Nat.floor ((N : ℝ) * alpha b) : ℝ)).trans
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (alpha_nonneg b)))
    _ = (N : ℝ) * ∑ b ∈ Finset.Icc 1 (N ^ 2), alpha b := (Finset.mul_sum ..).symm
    _ ≤ (N : ℝ) * ∑' b : ℕ, alpha b :=
        mul_le_mul_of_nonneg_left (summable_alpha.sum_le_tsum _ (fun b _ => alpha_nonneg b))
          (Nat.cast_nonneg N)

/-! ### Section 3: Weyl equidistribution on a closed monothetic subgroup of a torus -/

section WeylTorus

variable {ι : Type*} [Fintype ι]

private abbrev Torus (ι : Type*) := ι → AddCircle (1 : ℝ)

private def orbitSubgroup (v : Torus ι) : AddSubgroup (Torus ι) :=
  (AddSubgroup.zmultiples v).topologicalClosure

private instance orbitSubgroup_compact (v : Torus ι) : CompactSpace (orbitSubgroup v) :=
  isCompact_iff_compactSpace.1 (AddSubgroup.isClosed_topologicalClosure _).isCompact

private def orbitPosCompact (v : Torus ι) : TopologicalSpace.PositiveCompacts (orbitSubgroup v) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp [interior_univ]

private noncomputable def orbitHaar (v : Torus ι) : MeasureTheory.Measure (orbitSubgroup v) :=
  MeasureTheory.Measure.addHaarMeasure (orbitPosCompact v)

private instance orbitHaar_isAddHaar (v : Torus ι) :
    (orbitHaar v).IsAddHaarMeasure :=
  MeasureTheory.Measure.isAddHaarMeasure_addHaarMeasure (orbitPosCompact v)

private instance orbitHaar_isProb (v : Torus ι) :
    MeasureTheory.IsProbabilityMeasure (orbitHaar v) :=
  ⟨by simpa [orbitHaar, orbitPosCompact] using
    MeasureTheory.Measure.addHaarMeasure_self (K₀ := orbitPosCompact v)⟩

private def orbitGen (v : Torus ι) : orbitSubgroup v :=
  ⟨v, AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples v)⟩

private noncomputable def torusChar (v : Torus ι) (m : ι → ℤ) : C(orbitSubgroup v, ℂ) where
  toFun x := ∏ i : ι, ((AddCircle.toCircle (m i • x.1 i) : Circle) : ℂ)
  continuous_toFun := by
    have hterm : ∀ i : ι, Continuous (fun x : orbitSubgroup v => ((AddCircle.toCircle (m i • x.1 i) : Circle) : ℂ)) := fun i =>
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        ((continuous_zsmul (m i)).comp ((continuous_apply i).comp continuous_subtype_val)))
    fun_prop

private lemma torusChar_zero (v : Torus ι) : torusChar v 0 = 1 := by
  ext x
  simp [torusChar, AddCircle.toCircle_zero]

private lemma torusChar_add_coeff (v : Torus ι) (m₁ m₂ : ι → ℤ) :
    torusChar v (m₁ + m₂) = torusChar v m₁ * torusChar v m₂ := by
  ext x
  simp only [torusChar, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Pi.add_apply,
    add_zsmul, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma torusChar_neg_coeff (v : Torus ι) (m : ι → ℤ) :
    torusChar v (-m) = star (torusChar v m) := by
  ext x
  simp only [torusChar, ContinuousMap.coe_mk, ContinuousMap.star_apply, Pi.neg_apply,
    neg_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, star_prod]
  rfl

private lemma torusChar_map_add (v : Torus ι) (m : ι → ℤ) (x y : orbitSubgroup v) :
    torusChar v m (x + y) = torusChar v m x * torusChar v m y := by
  simp only [torusChar, ContinuousMap.coe_mk, AddSubgroup.coe_add, Pi.add_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma torusChar_map_zero (v : Torus ι) (m : ι → ℤ) :
    torusChar v m 0 = 1 := by
  simp [torusChar, AddCircle.toCircle_zero]

private lemma torusChar_map_nsmul (v : Torus ι) (m : ι → ℤ) (n : ℕ) (x : orbitSubgroup v) :
    torusChar v m (n • x) = (torusChar v m x) ^ n := by
  induction n with
  | zero => simp [torusChar_map_zero]
  | succ k ih =>
    rw [succ_nsmul, torusChar_map_add, ih, pow_succ]

private lemma torusChar_map_zsmul (v : Torus ι) (m : ι → ℤ) (k : ℤ) (x : orbitSubgroup v) :
    torusChar v m (k • x) = (torusChar v m x) ^ k := by
  cases k with
  | ofNat n => simp [torusChar_map_nsmul]
  | negSucc n =>
    have hinv : torusChar v m (-x) = (torusChar v m x)⁻¹ := by
      have h := torusChar_map_add v m x (-x)
      rw [add_neg_cancel, torusChar_map_zero] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    have hneg : Int.negSucc n • x = (n + 1) • (-x) := by
      rw [negSucc_zsmul, smul_neg]
    rw [hneg, torusChar_map_nsmul, hinv, inv_pow, zpow_negSucc]

private lemma torusChar_norm (v : Torus ι) (m : ι → ℤ) (x : orbitSubgroup v) :
    ‖torusChar v m x‖ = 1 := by
  simp [torusChar, norm_prod]

private lemma weyl_char (v : Torus ι) (m : ι → ℤ) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, torusChar v m (n • orbitGen v))
      atTop (𝓝 (∫ x, torusChar v m x ∂(orbitHaar v))) := by
  by_cases h1 : torusChar v m (orbitGen v) = 1
  · have hconst : ∀ x : orbitSubgroup v, torusChar v m x = 1 := by
      have hclosed : IsClosed {x : orbitSubgroup v | torusChar v m x = 1} :=
        isClosed_eq (torusChar v m).continuous continuous_const
      have hdense : Dense (Set.range (fun k : ℤ => k • orbitGen v)) := by
        intro x
        rw [mem_closure_iff]
        intro U hU hxU
        rw [isOpen_induced_iff] at hU
        rcases hU with ⟨V, hV, rfl⟩
        have hxcl : x.1 ∈ closure (AddSubgroup.zmultiples v : Set (Torus ι)) := x.2
        rw [mem_closure_iff] at hxcl
        obtain ⟨y, hyV, hyz⟩ := hxcl V hV hxU
        rcases AddSubgroup.mem_zmultiples_iff.1 hyz with ⟨k, rfl⟩
        refine ⟨k • orbitGen v, ?_, k, rfl⟩
        simpa [orbitGen] using hyV
      intro x
      have hsub : Set.range (fun k : ℤ => k • orbitGen v) ⊆ {x : orbitSubgroup v | torusChar v m x = 1} := by
        rintro _ ⟨k, rfl⟩
        simp [torusChar_map_zsmul, h1]
      exact hclosed.closure_subset_iff.2 hsub (hdense x)
    have hint : ∫ x, torusChar v m x ∂(orbitHaar v) = 1 := by
      have hfn : (fun x : orbitSubgroup v => torusChar v m x) = fun _ => (1 : ℂ) := funext hconst
      rw [hfn, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [hint]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Finset.sum_congr rfl fun n _ => hconst _, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN0]
  · have hint : ∫ x, torusChar v m x ∂(orbitHaar v) = 0 := by
      have hinv := MeasureTheory.integral_add_right_eq_self (μ := orbitHaar v)
        (fun x => torusChar v m x) (orbitGen v)
      have hmul : ∫ x, torusChar v m (x + orbitGen v) ∂(orbitHaar v) =
          torusChar v m (orbitGen v) * ∫ x, torusChar v m x ∂(orbitHaar v) := by
        have hfn : (fun x : orbitSubgroup v => torusChar v m (x + orbitGen v)) =
            fun x => torusChar v m (orbitGen v) * torusChar v m x := by
          funext x; rw [torusChar_map_add, mul_comm]
        rw [hfn, MeasureTheory.integral_const_mul]
      rw [hmul] at hinv
      have hsub : (torusChar v m (orbitGen v) - 1) * ∫ x, torusChar v m x ∂(orbitHaar v) = 0 := by
        linear_combination hinv
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 h1)
    rw [hint]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hden : 0 < ‖torusChar v m (orbitGen v) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (ε * ‖torusChar v m (orbitGen v) - 1‖))
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    rw [_root_.dist_zero_right]
    have hgeom : ∑ n ∈ Finset.range N, torusChar v m (n • orbitGen v) =
        ((torusChar v m (orbitGen v)) ^ N - 1) / (torusChar v m (orbitGen v) - 1) := by
      simp_rw [torusChar_map_nsmul]
      exact geom_sum_eq h1 N
    rw [hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
    have hnum : ‖(torusChar v m (orbitGen v)) ^ N - 1‖ ≤ 2 := by
      calc ‖(torusChar v m (orbitGen v)) ^ N - 1‖
          ≤ ‖(torusChar v m (orbitGen v)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, torusChar_norm, one_pow, norm_one]
        _ = 2 := by norm_num
    have hbound : (N : ℝ)⁻¹ * (‖(torusChar v m (orbitGen v)) ^ N - 1‖ / ‖torusChar v m (orbitGen v) - 1‖) ≤
        2 / ((N : ℝ) * ‖torusChar v m (orbitGen v) - 1‖) := by
      rw [inv_mul_eq_div, div_div, mul_comm (‖_‖) (N : ℝ)]
      exact div_le_div_of_nonneg_right hnum (mul_nonneg hNpos.le hden.le)
    refine lt_of_le_of_lt hbound ?_
    have hNge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hgt : 2 / (ε * ‖torusChar v m (orbitGen v) - 1‖) < (N : ℝ) := lt_of_lt_of_le hN₀ hNge
    rw [div_lt_iff₀ (by positivity)] at hgt ⊢
    nlinarith

private noncomputable def trigPolyAlg (v : Torus ι) : StarSubalgebra ℂ C(orbitSubgroup v, ℂ) where
  carrier := (Submodule.span ℂ (Set.range (torusChar v)) : Set C(orbitSubgroup v, ℂ))
  mul_mem' {f g} hf hg := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m₁, rfl⟩
      induction hg using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨m₂, rfl⟩
        rw [← torusChar_add_coeff]
        exact Submodule.subset_span ⟨m₁ + m₂, rfl⟩
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [mul_add]
        exact Submodule.add_mem _ ih₁ ih₂
      | smul c y _ ih =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c ih
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c ih
  one_mem' := by
    rw [← torusChar_zero v]
    exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' hf hg := Submodule.add_mem _ hf hg
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    have h : algebraMap ℂ C(orbitSubgroup v, ℂ) c = c • torusChar v 0 := by
      ext x; simp [torusChar_zero]
    rw [h]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {f} hf := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, rfl⟩
      rw [← torusChar_neg_coeff]
      exact Submodule.subset_span ⟨-m, rfl⟩
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [star_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih =>
      rw [star_smul]
      exact Submodule.smul_mem _ (star c) ih

private lemma trigPolyAlg_separatesPoints [DecidableEq ι] (v : Torus ι) :
    (trigPolyAlg v).SeparatesPoints := by
  intro x y hxy
  have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hex : ∃ i : ι, x.1 i ≠ y.1 i := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  let m : ι → ℤ := Pi.single i 1
  refine ⟨torusChar v m, ⟨torusChar v m, Submodule.subset_span ⟨m, rfl⟩, rfl⟩, ?_⟩
  have hval : ∀ z : orbitSubgroup v, torusChar v m z = ((AddCircle.toCircle (z.1 i) : Circle) : ℂ) := by
    intro z
    simp only [torusChar, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i]
    · simp [m]
    · intro j _ hji
      simp [m, Pi.single_eq_of_ne hji, AddCircle.toCircle_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hval x, hval y]
  intro heq
  have hcirc : AddCircle.toCircle (x.1 i) = AddCircle.toCircle (y.1 i) := Subtype.ext heq
  exact hi (AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) hcirc)

private lemma weyl_continuous_complex [DecidableEq ι] (v : Torus ι) (f : C(orbitSubgroup v, ℂ)) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (n • orbitGen v))
      atTop (𝓝 (∫ x, f x ∂(orbitHaar v))) := by
  have htrig : ∀ g ∈ trigPolyAlg v,
      Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, g (n • orbitGen v))
        atTop (𝓝 (∫ x, g x ∂(orbitHaar v))) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, rfl⟩
      exact weyl_char v m
    | zero =>
      simp only [ContinuousMap.zero_apply, Finset.sum_const_zero, mul_zero,
        MeasureTheory.integral_zero]
      exact tendsto_const_nhds
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hsum : (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (g₁ + g₂) (n • orbitGen v)) =
          (fun N : ℕ => ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g₁ (n • orbitGen v)) +
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g₂ (n • orbitGen v))) := by
        ext N
        simp [Finset.sum_add_distrib, mul_add]
      have hint : ∫ x, (g₁ + g₂) x ∂(orbitHaar v) =
          (∫ x, g₁ x ∂(orbitHaar v)) + ∫ x, g₂ x ∂(orbitHaar v) :=
        MeasureTheory.integral_add (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [hsum, hint]
      exact ih₁.add ih₂
    | smul c g _ ih =>
      have hsum : (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (c • g) (n • orbitGen v)) =
          (fun N : ℕ => c * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v))) := by
        ext N
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring
      have hint : ∫ x, (c • g) x ∂(orbitHaar v) = c * ∫ x, g x ∂(orbitHaar v) := by
        simpa [smul_eq_mul] using MeasureTheory.integral_const_mul c (fun x => g x)
      rw [hsum, hint]
      exact ih.const_mul c
  have hdense : (trigPolyAlg v).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (trigPolyAlg v) (trigPolyAlg_separatesPoints v)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_mem : f ∈ closure (trigPolyAlg v : Set C(orbitSubgroup v, ℂ)) := by
    have : f ∈ (trigPolyAlg v).topologicalClosure := hdense.symm ▸ trivial
    exact this
  rw [Metric.mem_closure_iff] at hf_mem
  obtain ⟨g, hg_mem, hfg⟩ := hf_mem (ε / 3) (by positivity)
  have hpt : ∀ x : orbitSubgroup v, ‖f x - g x‖ ≤ ε / 3 := by
    intro x
    have hle : ‖(f - g) x‖ ≤ ‖f - g‖ := ContinuousMap.norm_coe_le_norm (f - g) x
    have hdist : ‖f - g‖ < ε / 3 := by rwa [dist_eq_norm] at hfg
    exact hle.trans hdist.le
  have hg_lim := Metric.tendsto_atTop.1 (htrig g hg_mem) (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hg_lim
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 : ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • orbitGen v)) -
      ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v))‖ ≤ ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (f (n • orbitGen v) - g (n • orbitGen v))‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖f (n • orbitGen v) - g (n • orbitGen v)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (ε / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hpt _) (by positivity)
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have h2 : ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v)) -
      ∫ x, g x ∂(orbitHaar v)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N (le_trans (le_max_left _ _) hN)
  have h3 : ‖(∫ x, g x ∂(orbitHaar v)) - (∫ x, f x ∂(orbitHaar v))‖ ≤ ε / 3 := by
    rw [← MeasureTheory.integral_sub
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ x, (g x - f x) ∂(orbitHaar v)‖
        ≤ ∫ x, ‖g x - f x‖ ∂(orbitHaar v) := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (ε / 3) ∂(orbitHaar v) := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
          simpa [norm_sub_rev] using hpt x
      _ = ε / 3 := by simp
  rw [dist_eq_norm]
  calc ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • orbitGen v)) - ∫ x, f x ∂(orbitHaar v)‖
      = ‖(((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • orbitGen v)) -
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v))) +
         (((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v)) - ∫ x, g x ∂(orbitHaar v)) +
         ((∫ x, g x ∂(orbitHaar v)) - ∫ x, f x ∂(orbitHaar v))‖ := by ring_nf
    _ ≤ ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • orbitGen v)) -
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v))‖ +
        ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v)) - ∫ x, g x ∂(orbitHaar v)‖ +
        ‖(∫ x, g x ∂(orbitHaar v)) - ∫ x, f x ∂(orbitHaar v)‖ := by
        have htri1 := norm_add_le
          ((((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • orbitGen v)) -
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v))) +
           (((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v)) - ∫ x, g x ∂(orbitHaar v)))
          ((∫ x, g x ∂(orbitHaar v)) - ∫ x, f x ∂(orbitHaar v))
        have htri2 := norm_add_le
          (((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • orbitGen v)) -
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v)))
          (((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • orbitGen v)) - ∫ x, g x ∂(orbitHaar v))
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma weyl_continuous_real [DecidableEq ι] (v : Torus ι) (f : C(orbitSubgroup v, ℝ)) :
    Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, f (n • orbitGen v))
      atTop (𝓝 (∫ x, f x ∂(orbitHaar v))) := by
  let fc : C(orbitSubgroup v, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hlim := (Complex.continuous_re.tendsto _).comp (weyl_continuous_complex v fc)
  have h1 : (fun N : ℕ => (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, fc (n • orbitGen v)).re) =
      (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, f (n • orbitGen v)) := by
    ext N
    have hcast : ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (f (n • orbitGen v) : ℂ) =
        ((((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, f (n • orbitGen v) : ℝ) : ℂ) := by
      push_cast; rfl
    change (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (f (n • orbitGen v) : ℂ)).re = _
    rw [hcast, Complex.ofReal_re]
  have h2 : (∫ x, fc x ∂(orbitHaar v)).re = ∫ x, f x ∂(orbitHaar v) := by
    have hint : MeasureTheory.Integrable (fun x => fc x) (orbitHaar v) :=
      fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simpa [fc, Complex.reCLM_apply] using hcomm.symm
  rw [← h2]
  exact hlim.congr fun N => congrFun h1 N

end WeylTorus

/-! ### Section 4: Density of the truncated count `hB B n = l` -/

section TruncatedDensity

private lemma alpha_pos {b : ℕ} (hb : 0 < b) : 0 < alpha b := by
  unfold alpha
  exact inv_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hb) _)

private lemma alpha_lt_one {b : ℕ} (hb : 2 ≤ b) : alpha b < 1 := by
  unfold alpha
  rw [inv_lt_one_iff₀]
  right
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  exact Real.one_lt_rpow hb1 (by norm_num)

private lemma alpha_irrational {b : ℕ} (hb : 2 ≤ b) (hsq : Squarefree b) :
    ∀ k : ℤ, k ≠ 0 → k • ((alpha b : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro k hk heq
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at heq
  rcases AddSubgroup.mem_zmultiples_iff.1 heq with ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have hbpos : (0 : ℝ) < (b : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hmul : (m : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) := by
    have h1 : (m : ℝ) = (k : ℝ) / (b : ℝ) ^ ((3 : ℝ) / 2) := by
      simpa [alpha, div_eq_mul_inv] using hm
    exact (eq_div_iff hbpos.ne').1 h1
  have hsq_real : (m : ℝ) ^ 2 * (b : ℝ) ^ 3 = (k : ℝ) ^ 2 := by
    have h2 := congrArg (fun x : ℝ => x ^ 2) hmul
    simp only [mul_pow] at h2
    have hb3 : ((b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (b : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg b)]
      norm_num
    rwa [hb3] at h2
  have hsq_nat : m.natAbs ^ 2 * b ^ 3 = k.natAbs ^ 2 := by
    have hcast : ((m.natAbs ^ 2 * b ^ 3 : ℕ) : ℝ) = ((k.natAbs ^ 2 : ℕ) : ℝ) := by
      have hm_abs : ((m.natAbs : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
        have : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by simp [Int.cast_abs]
        rw [this, sq_abs]
      have hk_abs : ((k.natAbs : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
        have : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by simp [Int.cast_abs]
        rw [this, sq_abs]
      push_cast
      rw [hm_abs, hk_abs]
      exact hsq_real
    exact_mod_cast hcast
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.2 hk
  have hmpos : 0 < m.natAbs := by
    by_contra hm0
    have hm0' : m.natAbs = 0 := by omega
    rw [hm0', zero_pow (by norm_num), zero_mul] at hsq_nat
    have : k.natAbs ^ 2 ≠ 0 := pow_ne_zero 2 hkpos.ne'
    exact this hsq_nat.symm
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hb_fac : b.factorization p = 1 := by
    have hge1 : 1 ≤ b.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).1 (by simpa using hpb)
    have hle1 : b.factorization p ≤ 1 := by
      by_contra! h
      have hd : p * p ∣ b := by
        simpa [pow_two] using (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).2 h
      exact (Nat.prime_iff.1 hp).not_isUnit (hsq p hd)
    omega
  have hb3_ne : b ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
  have hfac := congrArg (fun n : ℕ => n.factorization p) hsq_nat
  simp only [Nat.factorization_mul (pow_ne_zero 2 hmpos.ne') hb3_ne,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hb_fac] at hfac
  omega

private lemma orbitHaar_coord_eq_zero {ι : Type*} [Fintype ι] (v : Torus ι) (i : ι)
    (hinf : ∀ k : ℤ, k ≠ 0 → k • v i ≠ 0) (c : AddCircle (1 : ℝ)) :
    orbitHaar v {x : orbitSubgroup v | x.1 i = c} = 0 := by
  let E : Set (orbitSubgroup v) := {x | x.1 i = c}
  have hE_closed : IsClosed E :=
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hE_meas : MeasurableSet E := hE_closed.measurableSet
  by_contra hne
  have hpos : 0 < (orbitHaar v E).toReal :=
    ENNReal.toReal_pos hne (MeasureTheory.measure_ne_top _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt ((orbitHaar v E).toReal)⁻¹
  let F : ℕ → Set (orbitSubgroup v) := fun k => (fun x => x + (k : ℤ) • orbitGen v) ⁻¹' E
  have hF_meas : ∀ k : ℕ, MeasurableSet (F k) := fun k =>
    hE_meas.preimage (continuous_add_const _).measurable
  have hF_eq : ∀ k : ℕ, orbitHaar v (F k) = orbitHaar v E := fun k =>
    MeasureTheory.measure_preimage_add_right (orbitHaar v) ((k : ℤ) • orbitGen v) E
  have hF_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) F := by
    intro k₁ _ k₂ _ hne'
    show Disjoint (F k₁) (F k₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : x.1 i + (k₁ : ℤ) • v i = c := by simpa [F, E, orbitGen] using hx₁
    have h2 : x.1 i + (k₂ : ℤ) • v i = c := by simpa [F, E, orbitGen] using hx₂
    have hdiff : ((k₁ : ℤ) - (k₂ : ℤ)) • v i = 0 := by
      rw [sub_zsmul]
      have h3 : (k₁ : ℤ) • v i = (k₂ : ℤ) • v i := add_left_cancel (h1.trans h2.symm)
      rw [h3, add_neg_cancel]
    exact hinf ((k₁ : ℤ) - (k₂ : ℤ)) (sub_ne_zero.2 (by exact_mod_cast hne')) hdiff
  have hsum_le : (M : ENNReal) * orbitHaar v E ≤ 1 := by
    calc (M : ENNReal) * orbitHaar v E
        = ∑ _k ∈ Finset.range M, orbitHaar v E := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range M, orbitHaar v (F k) := by
            refine Finset.sum_congr rfl fun k _ => (hF_eq k).symm
      _ = orbitHaar v (⋃ k ∈ Finset.range M, F k) :=
            (MeasureTheory.measure_biUnion_finset hF_disj (fun k _ => hF_meas k)).symm
      _ ≤ orbitHaar v Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.measure_univ
  have hreal : (M : ℝ) * (orbitHaar v E).toReal ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
    simpa [ENNReal.toReal_mul] using h1
  have hgt : 1 < (M : ℝ) * (orbitHaar v E).toReal := by
    have := (inv_lt_iff_one_lt_mul₀' hpos).1 hM
    linarith
  linarith

private lemma P_b_one {n : ℕ} (hn : 1 ≤ n) : P_b 1 n :=
  ⟨n, hn, by simp, by nlinarith⟩

private lemma P_b_iff_fract {b n : ℕ} (hb : 2 ≤ b) (hsq : Squarefree b) (hn : 1 ≤ n) :
    P_b b n ↔ 1 - alpha b < Int.fract ((n : ℝ) * alpha b) := by
  have hbpos : (0 : ℝ) < (b : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hb3 : ((b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (b : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg b)]
    norm_num
  have hnotint : ∀ m : ℕ, 1 ≤ m → Int.fract ((m : ℝ) * alpha b) ≠ 0 := by
    intro m hm h0
    rw [Int.fract_eq_zero_iff] at h0
    rcases h0 with ⟨z, hz⟩
    have hzero : (m : ℤ) • ((alpha b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨z, ?_⟩
      simpa [zsmul_eq_mul] using hz
    exact alpha_irrational hb hsq (m : ℤ) (by omega) hzero
  constructor
  · rintro ⟨a, ha, hlo, hhi⟩
    have hlo' : (n : ℝ) * alpha b ≤ (a : ℝ) := by
      have hsq1 : (n : ℝ) ≤ (a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) := by
        have : (n : ℝ) ^ 2 ≤ ((a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, hb3]; exact_mod_cast hlo
        nlinarith [show (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) by positivity]
      simpa [alpha, div_eq_mul_inv] using (div_le_iff₀ hbpos).2 hsq1
    have hhi' : (a : ℝ) < ((n : ℝ) + 1) * alpha b := by
      have hsq2 : (a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) < (n : ℝ) + 1 := by
        have : ((a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < ((n : ℝ) + 1) ^ 2 := by
          rw [mul_pow, hb3]; exact_mod_cast hhi
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
      simpa [alpha, div_eq_mul_inv] using (lt_div_iff₀ hbpos).2 hsq2
    have hlt_a : (n : ℝ) * alpha b < (a : ℝ) := by
      refine lt_of_le_of_ne hlo' fun heq => hnotint n hn ?_
      rw [Int.fract_eq_zero_iff]
      exact ⟨(a : ℤ), by simpa using heq.symm⟩
    have hfl_lt : (⌊(n : ℝ) * alpha b⌋ : ℝ) + 1 ≤ (a : ℝ) := by
      have h1 : ⌊(n : ℝ) * alpha b⌋ < (a : ℤ) := Int.floor_lt.2 (by exact_mod_cast hlt_a)
      exact_mod_cast Int.add_one_le_of_lt h1
    have hfract : Int.fract ((n : ℝ) * alpha b) = (n : ℝ) * alpha b - ⌊(n : ℝ) * alpha b⌋ := rfl
    linarith
  · intro hfr
    let k : ℤ := ⌊(n : ℝ) * alpha b⌋ + 1
    have hk_pos : 0 < k := by
      have hnn : 0 ≤ ⌊(n : ℝ) * alpha b⌋ :=
        Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg n) (alpha_nonneg b))
      omega
    let a : ℕ := k.toNat
    have ha_pos : 0 < a := by omega
    have ha_cast : (a : ℝ) = (⌊(n : ℝ) * alpha b⌋ : ℝ) + 1 := by
      have : (a : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hlo' : (n : ℝ) * alpha b ≤ (a : ℝ) := by
      rw [ha_cast]
      linarith [Int.lt_floor_add_one ((n : ℝ) * alpha b)]
    have hhi' : (a : ℝ) < ((n : ℝ) + 1) * alpha b := by
      rw [ha_cast]
      have hfract : Int.fract ((n : ℝ) * alpha b) = (n : ℝ) * alpha b - ⌊(n : ℝ) * alpha b⌋ := rfl
      linarith
    have hlo_sq : (n : ℝ) ^ 2 ≤ ((a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have h1 : (n : ℝ) ≤ (a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) :=
        (div_le_iff₀ hbpos).1 (by simpa [alpha, div_eq_mul_inv] using hlo')
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hhi_sq : ((a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < ((n : ℝ) + 1) ^ 2 := by
      have h2 : (a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) < (n : ℝ) + 1 :=
        (lt_div_iff₀ hbpos).1 (by simpa [alpha, div_eq_mul_inv] using hhi')
      nlinarith [show (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) by positivity]
    rw [mul_pow, hb3] at hlo_sq hhi_sq
    exact ⟨a, ha_pos, by exact_mod_cast hlo_sq, by exact_mod_cast hhi_sq⟩

private lemma liftIco_fract (g : ℝ → ℝ) (x : ℝ) :
    AddCircle.liftIco (1 : ℝ) 0 g (x : AddCircle (1 : ℝ)) = g (Int.fract x) := by
  have hcoe : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊x⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.fract, Int.cast_neg]
    ring
  rw [hcoe]
  exact AddCircle.liftIco_coe_apply (show Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) by
    rw [zero_add]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)

private noncomputable def bumpLowerFn (a δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - (1 - a)) / δ) ((1 - t) / δ)))

private noncomputable def bumpUpperFn (a δ t : ℝ) : ℝ :=
  max 0 (min 1 (max ((t - (1 - a - δ)) / δ) ((δ - t) / δ)))

private noncomputable def bumpLower (a δ : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hδ : 0 < δ) :
    C(AddCircle (1 : ℝ), ℝ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (bumpLowerFn a δ)
  continuous_toFun := by
    refine AddCircle.liftIco_continuous ?_ ?_
    · simp only [bumpLowerFn, zero_add]
      have h0 : (0 - (1 - a)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have h1 : (1 - 1 : ℝ) / δ = 0 := by simp
      rw [max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h0)),
          max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by rw [h1])))]
    · exact (by unfold bumpLowerFn; fun_prop : Continuous (bumpLowerFn a δ)).continuousOn

private noncomputable def bumpUpper (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    C(AddCircle (1 : ℝ), ℝ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (bumpUpperFn a δ)
  continuous_toFun := by
    refine AddCircle.liftIco_continuous ?_ ?_
    · simp only [bumpUpperFn, zero_add]
      have h0 : 1 ≤ (δ - 0) / δ := by rw [sub_zero, div_self hδ.ne']
      have h1 : 1 ≤ (1 - (1 - a - δ)) / δ := by
        rw [le_div_iff₀ hδ]; linarith
      rw [min_eq_left (le_trans h0 (le_max_right _ _)),
          min_eq_left (le_trans h1 (le_max_left _ _))]
    · exact (by unfold bumpUpperFn; fun_prop : Continuous (bumpUpperFn a δ)).continuousOn

private lemma bumpLower_bounds {a δ t : ℝ} :
    0 ≤ bumpLowerFn a δ t ∧ bumpLowerFn a δ t ≤ 1 := by
  unfold bumpLowerFn
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma bumpUpper_bounds {a δ t : ℝ} :
    0 ≤ bumpUpperFn a δ t ∧ bumpUpperFn a δ t ≤ 1 := by
  unfold bumpUpperFn
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma bumpLower_le_ind {a δ t : ℝ} (hδ : 0 < δ) (_ht0 : 0 ≤ t) (_ht1 : t < 1) :
    bumpLowerFn a δ t ≤ if 1 - a < t then 1 else 0 := by
  split_ifs with h
  · exact bumpLower_bounds.2
  · unfold bumpLowerFn
    have h1 : (t - (1 - a)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    exact max_le le_rfl (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1))

private lemma ind_le_bumpUpper {a δ t : ℝ} (hδ : 0 < δ) (_ht0 : 0 ≤ t) (_ht1 : t < 1) :
    (if 1 - a < t then (1 : ℝ) else 0) ≤ bumpUpperFn a δ t := by
  split_ifs with h
  · unfold bumpUpperFn
    have h1 : 1 ≤ (t - (1 - a - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [min_eq_left (le_trans h1 (le_max_left _ _)), max_eq_right zero_le_one]
  · exact bumpUpper_bounds.1

private lemma bumpUpper_sub_bumpLower_eq_zero {a δ t : ℝ} (hδ : 0 < δ)
    (_ht0 : 0 ≤ t) (_ht1 : t < 1)
    (haway : (δ ≤ t ∧ t ≤ 1 - a - δ) ∨ (1 - a + δ ≤ t ∧ t ≤ 1 - δ)) :
    bumpUpperFn a δ t - bumpLowerFn a δ t = 0 := by
  rcases haway with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu : bumpUpperFn a δ t = 0 := by
      unfold bumpUpperFn
      have ha : (t - (1 - a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have hb : (δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact max_eq_left (le_trans (min_le_right _ _) (max_le ha hb))
    have hl : bumpLowerFn a δ t = 0 := by
      unfold bumpLowerFn
      have ha : (t - (1 - a)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ha))
    rw [hu, hl, sub_self]
  · have hu : bumpUpperFn a δ t = 1 := by
      unfold bumpUpperFn
      have ha : 1 ≤ (t - (1 - a - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [min_eq_left (le_trans ha (le_max_left _ _)), max_eq_right zero_le_one]
    have hl : bumpLowerFn a δ t = 1 := by
      unfold bumpLowerFn
      have ha : 1 ≤ (t - (1 - a)) / δ := by rw [le_div_iff₀ hδ]; linarith
      have hb : 1 ≤ (1 - t) / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [min_eq_left (le_min ha hb), max_eq_right zero_le_one]
    rw [hu, hl, sub_self]

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (huv : ∀ i ∈ s, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hua := hu0 a (Finset.mem_insert_self a s)
    have huva := huv a (Finset.mem_insert_self a s)
    have hpu := Finset.prod_nonneg (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => huv i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul huva hih hpu (hua.trans huva)

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    ∏ i ∈ s, u i ≤ 1 := by
  have h := real_prod_le_prod s u (fun _ => 1) hu0 hu1
  simpa using h

private lemma hB_hasDensity (B l : ℕ) :
    ∃ d : ℝ, {n | hB B n = l}.HasDensity d := by
  by_cases hB0 : B = 0
  · subst hB0
    have h0 : ∀ n, hB 0 n = 0 := fun n => by simp [hB]
    by_cases hl : l = 0
    · subst hl
      refine ⟨1, ?_⟩
      unfold Set.HasDensity Set.partialDensity
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_
      have hS : {n | hB 0 n = 0} = Set.univ := by ext n; simp [h0]
      rw [hS, Set.inter_univ, Set.univ_inter]
      have hcard : (Set.Iio N).ncard = N := by
        rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
      rw [hcard]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact div_self hN0
    · refine ⟨0, ?_⟩
      unfold Set.HasDensity Set.partialDensity
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_
      have hS : {n | hB 0 n = l} = ∅ := by ext n; simp [h0, Ne.symm hl]
      rw [hS]
      simp
  · -- B ≥ 1
    let SB : Finset ℕ := (Finset.Icc 2 B).filter Squarefree
    let v : Torus SB := fun b => ((alpha b.1 : ℝ) : AddCircle (1 : ℝ))
    have hSB_ge2 : ∀ b : SB, 2 ≤ b.1 := fun b => (Finset.mem_Icc.1 (Finset.mem_filter.1 b.2).1).1
    have hSB_sqf : ∀ b : SB, Squarefree b.1 := fun b => (Finset.mem_filter.1 b.2).2
    have hSB_pos : ∀ b : SB, 0 < alpha b.1 := fun b => alpha_pos (by have := hSB_ge2 b; omega)
    have hSB_lt1 : ∀ b : SB, alpha b.1 < 1 := fun b => alpha_lt_one (hSB_ge2 b)
    -- For n ≥ 1, hB B n = 1 + #{b ∈ SB | P_b b n}
    have hhB_eq : ∀ n : ℕ, 1 ≤ n →
        hB B n = 1 + (Finset.univ.filter (fun b : SB => P_b b.1 n)).card := by
      intro n hn
      unfold hB
      have hsplit : ((Finset.Icc 1 B).filter Squarefree).filter (fun b => P_b b n) =
          insert 1 (SB.filter (fun b => P_b b n)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, SB]
        constructor
        · rintro ⟨⟨⟨hb1, hbB⟩, hsq⟩, hpb⟩
          by_cases hb1' : b = 1
          · exact Or.inl hb1'
          · exact Or.inr ⟨⟨⟨by omega, hbB⟩, hsq⟩, hpb⟩
        · rintro (rfl | ⟨⟨⟨hb2, hbB⟩, hsq⟩, hpb⟩)
          · exact ⟨⟨⟨le_rfl, by omega⟩, squarefree_one⟩, P_b_one hn⟩
          · exact ⟨⟨⟨by omega, hbB⟩, hsq⟩, hpb⟩
      have hnotmem : (1 : ℕ) ∉ SB.filter (fun b => P_b b n) := by
        simp [SB]
      rw [hsplit, Finset.card_insert_of_notMem hnotmem, add_comm]
      congr 1
      refine Finset.card_bij (fun b hb => (⟨b, (Finset.mem_filter.1 hb).1⟩ : SB)) ?_ ?_ ?_
      · intro b hb; simp [(Finset.mem_filter.1 hb).2]
      · intro b₁ _ b₂ _ h; exact congrArg Subtype.val h
      · intro b hb; exact ⟨b.1, Finset.mem_filter.2 ⟨b.2, (Finset.mem_filter.1 hb).2⟩, rfl⟩
    -- Define the indicator on orbitSubgroup v corresponding to subset A : Finset SB
    let ind_b (b : SB) (x : orbitSubgroup v) : ℝ :=
      AddCircle.liftIco (1 : ℝ) 0 (fun t => if 1 - alpha b.1 < t then 1 else 0) (x.1 b)
    let ind_A (A : Finset SB) (x : orbitSubgroup v) : ℝ :=
      (∏ b ∈ A, ind_b b x) * (∏ b ∈ Finset.univ \ A, (1 - ind_b b x))
    let f_l (x : orbitSubgroup v) : ℝ :=
      ∑ A ∈ Finset.univ.filter (fun A : Finset SB => 1 + A.card = l), ind_A A x
    -- Check that for n ≥ 1, f_l (n • orbitGen v) = if hB B n = l then 1 else 0
    have hfl_eval : ∀ n : ℕ, 1 ≤ n →
        f_l (n • orbitGen v) = if hB B n = l then 1 else 0 := by
      intro n hn
      have hind_b : ∀ b : SB, ind_b b (n • orbitGen v) = if P_b b.1 n then 1 else 0 := by
        intro b
        have hcoord : (n • orbitGen v).1 b = (((n : ℝ) * alpha b.1 : ℝ) : AddCircle (1 : ℝ)) := by
          simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, orbitGen, v]
          rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
        simp only [ind_b, hcoord, liftIco_fract]
        by_cases hp : P_b b.1 n
        · have hfr := (P_b_iff_fract (hSB_ge2 b) (hSB_sqf b) hn).1 hp
          simp [hp, hfr]
        · have hfr : ¬(1 - alpha b.1 < Int.fract ((n : ℝ) * alpha b.1)) :=
            fun h => hp ((P_b_iff_fract (hSB_ge2 b) (hSB_sqf b) hn).2 h)
          simp [hp, hfr]
      let An : Finset SB := Finset.univ.filter (fun b : SB => P_b b.1 n)
      have hind_A : ∀ A : Finset SB, ind_A A (n • orbitGen v) = if A = An then 1 else 0 := by
        intro A
        by_cases hA : A = An
        · subst hA
          simp only [ind_A, hind_b, ↓reduceIte]
          have h1 : ∏ b ∈ An, (if P_b b.1 n then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun b hb => by simp [(Finset.mem_filter.1 hb).2]
          have h2 : ∏ b ∈ Finset.univ \ An, (1 - if P_b b.1 n then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun b hb => by
              have hnot : ¬P_b b.1 n := by
                have := (Finset.mem_sdiff.1 hb).2
                simpa [An] using this
              simp [hnot]
          rw [h1, h2, mul_one]
        · simp only [ind_A, hind_b, hA, ↓reduceIte]
          have hne_elem : (∃ b ∈ A, ¬P_b b.1 n) ∨ (∃ b ∈ Finset.univ \ A, P_b b.1 n) := by
            by_contra hall
            push Not at hall
            apply hA
            ext b
            simp only [An, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hb => hall.1 b hb,
              fun hp => by_contra fun hna => hall.2 b (Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hna⟩) hp⟩
          rcases hne_elem with ⟨b, hbA, hnp⟩ | ⟨b, hbA, hp⟩
          · rw [Finset.prod_eq_zero hbA (by simp [hnp]), zero_mul]
          · rw [Finset.prod_eq_zero hbA (by simp [hp]), mul_zero]
      simp only [f_l, hind_A, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hhB_eq n hn]
    -- Now sandwich f_l between continuous functions f_l⁻ δ ≤ f_l ≤ f_l⁺ δ for any δ > 0
    let f_l_lo (δ : ℝ) (hδ : 0 < δ) : C(orbitSubgroup v, ℝ) :=
      ∑ A ∈ Finset.univ.filter (fun A : Finset SB => 1 + A.card = l),
        (∏ b ∈ A, (bumpLower (alpha b.1) δ (hSB_pos b) (hSB_lt1 b) hδ).comp
            ⟨fun x : orbitSubgroup v => x.1 b, (continuous_apply b).comp continuous_subtype_val⟩) *
        (∏ b ∈ Finset.univ \ A, (1 - (bumpUpper (alpha b.1) δ (hSB_pos b) hδ).comp
            ⟨fun x : orbitSubgroup v => x.1 b, (continuous_apply b).comp continuous_subtype_val⟩))
    let f_l_hi (δ : ℝ) (hδ : 0 < δ) : C(orbitSubgroup v, ℝ) :=
      ∑ A ∈ Finset.univ.filter (fun A : Finset SB => 1 + A.card = l),
        (∏ b ∈ A, (bumpUpper (alpha b.1) δ (hSB_pos b) hδ).comp
            ⟨fun x : orbitSubgroup v => x.1 b, (continuous_apply b).comp continuous_subtype_val⟩) *
        (∏ b ∈ Finset.univ \ A, (1 - (bumpLower (alpha b.1) δ (hSB_pos b) (hSB_lt1 b) hδ).comp
            ⟨fun x : orbitSubgroup v => x.1 b, (continuous_apply b).comp continuous_subtype_val⟩))
    -- Pointwise inequalities: f_l_lo δ x ≤ f_l x ≤ f_l_hi δ x
    have hlo_le : ∀ (δ : ℝ) (hδ : 0 < δ) (x : orbitSubgroup v),
        f_l_lo δ hδ x ≤ f_l x := by
      intro δ hδ x
      simp only [f_l_lo, f_l, ContinuousMap.coe_sum, ContinuousMap.coe_mul,
        ContinuousMap.coe_prod, ContinuousMap.coe_sub, ContinuousMap.coe_one,
        ContinuousMap.coe_comp, ContinuousMap.coe_mk, Finset.sum_apply, Pi.mul_apply,
        Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
      refine Finset.sum_le_sum fun A _ => ?_
      have hcoord : ∀ b : SB, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ x.1 b = (t : AddCircle (1 : ℝ)) := by
        intro b
        obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
        refine ⟨Int.fract t, Int.fract_nonneg t, Int.fract_lt_one t, ?_⟩
        rw [← ht, QuotientAddGroup.eq]
        refine AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊t⌋, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.fract, Int.cast_neg]; ring
      have h1 : ∀ b : SB, 0 ≤ bumpLower (alpha b.1) δ (hSB_pos b) (hSB_lt1 b) hδ (x.1 b) ∧
          bumpLower (alpha b.1) δ (hSB_pos b) (hSB_lt1 b) hδ (x.1 b) ≤ ind_b b x := by
        intro b
        obtain ⟨t, ht0, ht1, hxt⟩ := hcoord b
        simp only [bumpLower, ContinuousMap.coe_mk, ind_b, hxt,
          AddCircle.liftIco_coe_apply (show t ∈ Set.Ico (0 : ℝ) (0 + 1) by simpa using ⟨ht0, ht1⟩)]
        exact ⟨bumpLower_bounds.1, bumpLower_le_ind hδ ht0 ht1⟩
      have h2 : ∀ b : SB, 0 ≤ 1 - bumpUpper (alpha b.1) δ (hSB_pos b) hδ (x.1 b) ∧
          1 - bumpUpper (alpha b.1) δ (hSB_pos b) hδ (x.1 b) ≤ 1 - ind_b b x := by
        intro b
        obtain ⟨t, ht0, ht1, hxt⟩ := hcoord b
        simp only [bumpUpper, ContinuousMap.coe_mk, ind_b, hxt,
          AddCircle.liftIco_coe_apply (show t ∈ Set.Ico (0 : ℝ) (0 + 1) by simpa using ⟨ht0, ht1⟩)]
        exact ⟨by linarith [bumpUpper_bounds (a := alpha b.1) (δ := δ) (t := t)],
          by linarith [ind_le_bumpUpper (a := alpha b.1) hδ ht0 ht1]⟩
      exact mul_le_mul (real_prod_le_prod _ _ _ (fun b _ => (h1 b).1) (fun b _ => (h1 b).2))
        (real_prod_le_prod _ _ _ (fun b _ => (h2 b).1) (fun b _ => (h2 b).2))
        (Finset.prod_nonneg (fun b _ => (h2 b).1))
        (Finset.prod_nonneg (fun b _ => (h1 b).1.trans (h1 b).2))
    have hhi_ge : ∀ (δ : ℝ) (hδ : 0 < δ) (x : orbitSubgroup v),
        f_l x ≤ f_l_hi δ hδ x := by
      intro δ hδ x
      simp only [f_l_hi, f_l, ContinuousMap.coe_sum, ContinuousMap.coe_mul,
        ContinuousMap.coe_prod, ContinuousMap.coe_sub, ContinuousMap.coe_one,
        ContinuousMap.coe_comp, ContinuousMap.coe_mk, Finset.sum_apply, Pi.mul_apply,
        Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
      refine Finset.sum_le_sum fun A _ => ?_
      have hcoord : ∀ b : SB, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ x.1 b = (t : AddCircle (1 : ℝ)) := by
        intro b
        obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
        refine ⟨Int.fract t, Int.fract_nonneg t, Int.fract_lt_one t, ?_⟩
        rw [← ht, QuotientAddGroup.eq]
        refine AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊t⌋, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.fract, Int.cast_neg]; ring
      have h1 : ∀ b : SB, 0 ≤ ind_b b x ∧
          ind_b b x ≤ bumpUpper (alpha b.1) δ (hSB_pos b) hδ (x.1 b) := by
        intro b
        obtain ⟨t, ht0, ht1, hxt⟩ := hcoord b
        simp only [bumpUpper, ContinuousMap.coe_mk, ind_b, hxt,
          AddCircle.liftIco_coe_apply (show t ∈ Set.Ico (0 : ℝ) (0 + 1) by simpa using ⟨ht0, ht1⟩)]
        exact ⟨by split_ifs <;> norm_num, ind_le_bumpUpper hδ ht0 ht1⟩
      have h2 : ∀ b : SB, 0 ≤ 1 - ind_b b x ∧
          1 - ind_b b x ≤ 1 - bumpLower (alpha b.1) δ (hSB_pos b) (hSB_lt1 b) hδ (x.1 b) := by
        intro b
        obtain ⟨t, ht0, ht1, hxt⟩ := hcoord b
        simp only [bumpLower, ContinuousMap.coe_mk, ind_b, hxt,
          AddCircle.liftIco_coe_apply (show t ∈ Set.Ico (0 : ℝ) (0 + 1) by simpa using ⟨ht0, ht1⟩)]
        exact ⟨by split_ifs <;> norm_num, by linarith [bumpLower_le_ind (a := alpha b.1) hδ ht0 ht1]⟩
      exact mul_le_mul (real_prod_le_prod _ _ _ (fun b _ => (h1 b).1) (fun b _ => (h1 b).2))
        (real_prod_le_prod _ _ _ (fun b _ => (h2 b).1) (fun b _ => (h2 b).2))
        (Finset.prod_nonneg (fun b _ => (h2 b).1))
        (Finset.prod_nonneg (fun b _ => (h1 b).1.trans (h1 b).2))
    -- Show ∫ (f_l_hi δ - f_l_lo δ) → 0 as δ → 0⁺ (using δ_k = 1 / (k + 1))
    have hdiff_tendsto : Tendsto (fun k : ℕ =>
        ∫ x, (f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) x -
              f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x) ∂(orbitHaar v)) atTop (𝓝 0) := by
      have hbound : ∀ (k : ℕ) (x : orbitSubgroup v),
          ‖f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) x -
           f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x‖ ≤
          ((Finset.univ.filter (fun A : Finset SB => 1 + A.card = l)).card : ℝ) := by
        intro k x
        have hnn : 0 ≤ f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) x -
            f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x :=
          sub_nonneg.2 ((hlo_le _ _ x).trans (hhi_ge _ _ x))
        rw [Real.norm_of_nonneg hnn]
        have hhi_le : f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) x ≤
            ((Finset.univ.filter (fun A : Finset SB => 1 + A.card = l)).card : ℝ) := by
          simp only [f_l_hi, ContinuousMap.coe_sum, ContinuousMap.coe_mul,
            ContinuousMap.coe_prod, ContinuousMap.coe_sub, ContinuousMap.coe_one,
            ContinuousMap.coe_comp, ContinuousMap.coe_mk, Finset.sum_apply, Pi.mul_apply,
            Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
          calc ∑ A ∈ Finset.univ.filter (fun A : Finset SB => 1 + A.card = l), _
              ≤ ∑ _A ∈ Finset.univ.filter (fun A : Finset SB => 1 + A.card = l), (1 : ℝ) := by
                refine Finset.sum_le_sum fun A _ => ?_
                have hp1 : ∏ b ∈ A, bumpUpper (alpha b.1) ((k + 1 : ℝ)⁻¹) (hSB_pos b) (by positivity) (x.1 b) ≤ 1 :=
                  real_prod_le_one A _ (fun b _ => by
                    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
                    rw [← ht]; simp only [bumpUpper, ContinuousMap.coe_mk, liftIco_fract]; exact bumpUpper_bounds.1)
                    (fun b _ => by
                    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
                    rw [← ht]; simp only [bumpUpper, ContinuousMap.coe_mk, liftIco_fract]; exact bumpUpper_bounds.2)
                have hp2 : ∏ b ∈ Finset.univ \ A, (1 - bumpLower (alpha b.1) ((k + 1 : ℝ)⁻¹) (hSB_pos b) (hSB_lt1 b) (by positivity) (x.1 b)) ≤ 1 :=
                  real_prod_le_one (Finset.univ \ A) _ (fun b _ => by
                    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
                    rw [← ht]; simp only [bumpLower, ContinuousMap.coe_mk, liftIco_fract]; linarith [bumpLower_bounds (a := alpha b.1) (δ := (k + 1 : ℝ)⁻¹) (t := Int.fract t)])
                    (fun b _ => by
                    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
                    rw [← ht]; simp only [bumpLower, ContinuousMap.coe_mk, liftIco_fract]; linarith [bumpLower_bounds (a := alpha b.1) (δ := (k + 1 : ℝ)⁻¹) (t := Int.fract t)])
                have hp2_0 : 0 ≤ ∏ b ∈ Finset.univ \ A, (1 - bumpLower (alpha b.1) ((k + 1 : ℝ)⁻¹) (hSB_pos b) (hSB_lt1 b) (by positivity) (x.1 b)) :=
                  Finset.prod_nonneg (fun b _ => by
                    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
                    rw [← ht]; simp only [bumpLower, ContinuousMap.coe_mk, liftIco_fract]; linarith [bumpLower_bounds (a := alpha b.1) (δ := (k + 1 : ℝ)⁻¹) (t := Int.fract t)])
                nlinarith
            _ = _ := by simp
        have hlo_0 : 0 ≤ f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x := by
          simp only [f_l_lo, ContinuousMap.coe_sum, ContinuousMap.coe_mul,
            ContinuousMap.coe_prod, ContinuousMap.coe_sub, ContinuousMap.coe_one,
            ContinuousMap.coe_comp, ContinuousMap.coe_mk, Finset.sum_apply, Pi.mul_apply,
            Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
          refine Finset.sum_nonneg fun A _ => mul_nonneg
            (Finset.prod_nonneg fun b _ => by
              obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
              rw [← ht]; simp only [bumpLower, ContinuousMap.coe_mk, liftIco_fract]; exact bumpLower_bounds.1)
            (Finset.prod_nonneg fun b _ => by
              obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
              rw [← ht]; simp only [bumpUpper, ContinuousMap.coe_mk, liftIco_fract]; linarith [bumpUpper_bounds (a := alpha b.1) (δ := (k + 1 : ℝ)⁻¹) (t := Int.fract t)])
        linarith
      -- Bad set of measure 0
      let Bad : Set (orbitSubgroup v) :=
        ⋃ b : SB, ({x | x.1 b = 0} ∪ {x | x.1 b = ((1 - alpha b.1 : ℝ) : AddCircle (1 : ℝ))})
      have hBad_zero : orbitHaar v Bad = 0 := by
        refine MeasureTheory.measure_iUnion_null fun b => ?_
        refine MeasureTheory.measure_union_null ?_ ?_
        · exact orbitHaar_coord_eq_zero v b (alpha_irrational (hSB_ge2 b) (hSB_sqf b)) 0
        · exact orbitHaar_coord_eq_zero v b (alpha_irrational (hSB_ge2 b) (hSB_sqf b)) _
      have hae : ∀ᵐ x ∂(orbitHaar v),
          Tendsto (fun k : ℕ => f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) x -
              f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x) atTop (𝓝 0) := by
        filter_upwards [MeasureTheory.compl_mem_ae_iff.2 hBad_zero] with x hx
        have hnotbad : ∀ b : SB, x.1 b ≠ 0 ∧ x.1 b ≠ ((1 - alpha b.1 : ℝ) : AddCircle (1 : ℝ)) := by
          intro b
          have hnb : x ∉ ({y : orbitSubgroup v | y.1 b = 0} ∪ {y | y.1 b = ((1 - alpha b.1 : ℝ) : AddCircle (1 : ℝ))}) :=
            fun hm => hx (Set.mem_iUnion.2 ⟨b, hm⟩)
          exact ⟨fun h => hnb (Or.inl h), fun h => hnb (Or.inr h)⟩
        have hev : ∀ b : SB, ∀ᶠ k : ℕ in atTop,
            bumpUpper (alpha b.1) ((k + 1 : ℝ)⁻¹) (hSB_pos b) (by positivity) (x.1 b) =
            bumpLower (alpha b.1) ((k + 1 : ℝ)⁻¹) (hSB_pos b) (hSB_lt1 b) (by positivity) (x.1 b) := by
          intro b
          obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 b)
          let u := Int.fract t
          have hu0 : 0 ≤ u := Int.fract_nonneg t
          have hu1 : u < 1 := Int.fract_lt_one t
          have hxu : x.1 b = (u : AddCircle (1 : ℝ)) := by
            rw [← ht, QuotientAddGroup.eq]
            refine AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊t⌋, ?_⟩
            simp only [zsmul_eq_mul, mul_one, u, Int.fract, Int.cast_neg]; ring
          have hu_ne0 : u ≠ 0 := by
            intro h0; exact (hnotbad b).1 (by rw [hxu, h0]; rfl)
          have hu_nea : u ≠ 1 - alpha b.1 := by
            intro ha; exact (hnotbad b).2 (by rw [hxu, ha])
          have hpos_dist : 0 < min (min u (1 - u)) |u - (1 - alpha b.1)| := by
            have h1 : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_ne0)
            have h2 : 0 < 1 - u := by linarith
            have h3 : 0 < |u - (1 - alpha b.1)| := abs_pos.2 (sub_ne_zero.2 hu_nea)
            exact lt_min (lt_min h1 h2) h3
          obtain ⟨K, hK⟩ := exists_nat_gt (min (min u (1 - u)) |u - (1 - alpha b.1)|)⁻¹
          filter_upwards [Filter.eventually_ge_atTop K] with k hk
          have hδ_le : (k + 1 : ℝ)⁻¹ ≤ min (min u (1 - u)) |u - (1 - alpha b.1)| := by
            have hK' : (min (min u (1 - u)) |u - (1 - alpha b.1)|)⁻¹ < (k + 1 : ℝ) := by
              have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            exact (inv_le_comm₀ (by positivity) hpos_dist).2 hK'.le
          have hδ1 : (k + 1 : ℝ)⁻¹ ≤ u := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_left _ _))
          have hδ2 : (k + 1 : ℝ)⁻¹ ≤ 1 - u := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_right _ _))
          have hδ3 : (k + 1 : ℝ)⁻¹ ≤ |u - (1 - alpha b.1)| := le_trans hδ_le (min_le_right _ _)
          have haway : ((k + 1 : ℝ)⁻¹ ≤ u ∧ u ≤ 1 - alpha b.1 - (k + 1 : ℝ)⁻¹) ∨
              (1 - alpha b.1 + (k + 1 : ℝ)⁻¹ ≤ u ∧ u ≤ 1 - (k + 1 : ℝ)⁻¹) := by
            rcases lt_or_gt_of_ne hu_nea with hlt | hgt
            · left; rw [abs_of_neg (by linarith)] at hδ3; exact ⟨hδ1, by linarith⟩
            · right; rw [abs_of_pos (by linarith)] at hδ3; exact ⟨by linarith, by linarith⟩
          simp only [bumpUpper, bumpLower, ContinuousMap.coe_mk, hxu,
            AddCircle.liftIco_coe_apply (show u ∈ Set.Ico (0 : ℝ) (0 + 1) by simpa using ⟨hu0, hu1⟩)]
          exact sub_eq_zero.1 (bumpUpper_sub_bumpLower_eq_zero (by positivity) hu0 hu1 haway)
        have hall : ∀ᶠ k : ℕ in atTop, ∀ b : SB,
            bumpUpper (alpha b.1) ((k + 1 : ℝ)⁻¹) (hSB_pos b) (by positivity) (x.1 b) =
            bumpLower (alpha b.1) ((k + 1 : ℝ)⁻¹) (hSB_pos b) (hSB_lt1 b) (by positivity) (x.1 b) :=
          Filter.eventually_all.2 hev
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hall] with k hk
        symm
        rw [sub_eq_zero]
        simp only [f_l_hi, f_l_lo, ContinuousMap.coe_sum, ContinuousMap.coe_mul,
          ContinuousMap.coe_prod, ContinuousMap.coe_sub, ContinuousMap.coe_one,
          ContinuousMap.coe_comp, ContinuousMap.coe_mk, Finset.sum_apply, Pi.mul_apply,
          Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
        refine Finset.sum_congr rfl fun A _ => ?_
        congr 1
        · exact Finset.prod_congr rfl fun b _ => hk b
        · exact Finset.prod_congr rfl fun b _ => by rw [hk b]
      simpa using MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ => ((Finset.univ.filter (fun A : Finset SB => 1 + A.card = l)).card : ℝ))
        (fun k => ((f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) -
          f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity)).continuous.aestronglyMeasurable))
        (MeasureTheory.integrable_const _)
        (fun k => Filter.Eventually.of_forall (hbound k))
        hae
    -- Now let d := limsup / sSup of ∫ f_l_lo ((k+1)⁻¹) (or just use Cauchyness of the two integrals!)
    have hmono_int : ∀ k₁ k₂ : ℕ,
        ∫ x, f_l_lo ((k₁ + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v) ≤
        ∫ x, f_l_hi ((k₂ + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v) := by
      intro k₁ k₂
      refine MeasureTheory.integral_mono
        ((f_l_lo _ _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((f_l_hi _ _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun x => (hlo_le _ _ x).trans (hhi_ge _ _ x)
    let d : ℝ := sSup (Set.range fun k : ℕ => ∫ x, f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v))
    have hbdd : BddAbove (Set.range fun k : ℕ => ∫ x, f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v)) :=
      ⟨∫ x, f_l_hi ((0 + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v), by
        rintro _ ⟨k, rfl⟩; simpa using hmono_int k 0⟩
    have hlo_le_d : ∀ k : ℕ, ∫ x, f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v) ≤ d :=
      fun k => le_csSup hbdd ⟨k, rfl⟩
    have hd_le_hi : ∀ k : ℕ, d ≤ ∫ x, f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v) :=
      fun k => csSup_le (Set.range_nonempty _) (by rintro _ ⟨k', rfl⟩; exact hmono_int k' k)
    refine ⟨d, ?_⟩
    unfold Set.HasDensity Set.partialDensity
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdiff_ev := Metric.tendsto_atTop.1 hdiff_tendsto (ε / 2) (by positivity)
    obtain ⟨k, hk⟩ := hdiff_ev
    have hdiff_k : (∫ x, f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v)) -
        (∫ x, f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) x ∂(orbitHaar v)) < ε / 2 := by
      have h1 := hk k le_rfl
      rw [_root_.dist_zero_right] at h1
      rw [← MeasureTheory.integral_sub
        ((f_l_hi _ _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((f_l_lo _ _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      exact lt_of_le_of_lt (le_abs_self _) h1
    have hweyl_lo := Metric.tendsto_atTop.1 (weyl_continuous_real v (f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity)))
      (ε / 4) (by positivity)
    have hweyl_hi := Metric.tendsto_atTop.1 (weyl_continuous_real v (f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity)))
      (ε / 4) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hweyl_lo
    obtain ⟨N₂, hN₂⟩ := hweyl_hi
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / ε)
    refine ⟨max (max N₁ N₂) (max N₃ 2), fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNge2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hinvN : (1 : ℝ) / (N : ℝ) < ε / 4 := by
      have hgt : 4 / ε < (N : ℝ) := lt_of_lt_of_le hN₃ (by exact_mod_cast hN3)
      rw [div_lt_iff₀ hε] at hgt
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hpd_eq : (({n | hB B n = l} ∩ Set.univ ∩ Set.Iio N).ncard : ℝ) /
        ((Set.univ ∩ Set.Iio N).ncard : ℝ) =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (if hB B n = l then (1 : ℝ) else 0) := by
      rw [Set.inter_univ, Set.univ_inter]
      have hden : (Set.Iio N).ncard = N := by
        rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
      have hnum : ({n | hB B n = l} ∩ Set.Iio N).ncard =
          ((Finset.range N).filter (fun n => hB B n = l)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext n; simp [Set.mem_Iio, and_comm]
      rw [hden, hnum, div_eq_inv_mul]
      congr 1
      rw [Finset.sum_boole]
    rw [hpd_eq, Real.dist_eq]
    have hsum_diff : |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (if hB B n = l then (1 : ℝ) else 0) -
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f_l (n • orbitGen v)| ≤ 1 / (N : ℝ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hNpos]
      have hrange : ∑ n ∈ Finset.range N, ((if hB B n = l then (1 : ℝ) else 0) - f_l (n • orbitGen v)) =
          (if hB B 0 = l then (1 : ℝ) else 0) - f_l (0 • orbitGen v) := by
        rw [Finset.sum_eq_single 0]
        · intro n hn hn0
          rw [hfl_eval n (by omega), sub_self]
        · intro h0; exact (h0 (Finset.mem_range.2 (by omega))).elim
      rw [hrange]
      have h0_le : |(if hB B 0 = l then (1 : ℝ) else 0) - f_l (0 • orbitGen v)| ≤ 1 := by
        have hf0_ge : 0 ≤ f_l (0 • orbitGen v) := by
          refine Finset.sum_nonneg fun A _ => mul_nonneg
            (Finset.prod_nonneg fun b _ => by
              obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ((0 • orbitGen v).1 b)
              dsimp only [ind_b]; rw [← ht, liftIco_fract]; split_ifs <;> norm_num)
            (Finset.prod_nonneg fun b _ => by
              obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ((0 • orbitGen v).1 b)
              dsimp only [ind_b]; rw [← ht, liftIco_fract]; split_ifs <;> norm_num)
        have hf0_le : f_l (0 • orbitGen v) ≤ 1 := by
          have hind0 : ∀ b : SB, ind_b b (0 • orbitGen v) = 0 := by
            intro b
            have h0c : (0 • orbitGen v).1 b = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
            dsimp only [ind_b]
            rw [h0c, AddCircle.liftIco_coe_apply (show (0 : ℝ) ∈ Set.Ico 0 (0 + 1) by norm_num)]
            have : ¬(1 - alpha b.1 < 0) := by linarith [hSB_lt1 b]
            simp [this]
          have hA0 : ∀ A : Finset SB, ind_A A (0 • orbitGen v) = if A = ∅ then 1 else 0 := by
            intro A
            by_cases hAe : A = ∅
            · subst hAe
              simp only [ind_A, Finset.prod_empty, one_mul, Finset.sdiff_empty]
              exact Finset.prod_eq_one fun b _ => by rw [hind0 b, sub_zero]
            · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hAe
              simp only [ind_A, hAe, ↓reduceIte]
              rw [Finset.prod_eq_zero hb (hind0 b), zero_mul]
          simp only [f_l, hA0, Finset.sum_ite_eq']
          split_ifs <;> norm_num
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
      rw [one_div]
      exact mul_le_of_le_one_right (inv_nonneg.2 hNpos.le) h0_le
    have hsum_lo : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f_l_lo ((k + 1 : ℝ)⁻¹) (by positivity) (n • orbitGen v) ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f_l (n • orbitGen v) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hlo_le _ _ _) (inv_nonneg.2 hNpos.le)
    have hsum_hi : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f_l (n • orbitGen v) ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f_l_hi ((k + 1 : ℝ)⁻¹) (by positivity) (n • orbitGen v) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hhi_ge _ _ _) (inv_nonneg.2 hNpos.le)
    have hw1 := Real.dist_eq _ _ ▸ hN₁ N hN1
    have hw2 := Real.dist_eq _ _ ▸ hN₂ N hN2
    rw [abs_lt] at hw1 hw2 ⊢
    rw [abs_le] at hsum_diff
    have hlo_d := hlo_le_d k
    have hd_hi := hd_le_hi k
    constructor <;> linarith

end TruncatedDensity

/-! ### Section 5: Passage to the limit `B → ∞` and `∑' l, δ l = 1` -/

section LimitAndSum

private noncomputable def tailR (B : ℕ) : ℝ :=
  ∑' b : ℕ, if B < b then alpha b else 0

private lemma tailR_nonneg (B : ℕ) : 0 ≤ tailR B := by
  unfold tailR
  exact tsum_nonneg fun b => by split_ifs <;> [exact alpha_nonneg b; exact le_rfl]

private lemma tailR_tendsto : Tendsto tailR atTop (𝓝 0) := by
  have hsum : Tendsto (fun B : ℕ => ∑ b ∈ Finset.range (B + 1), alpha b) atTop (𝓝 (∑' b, alpha b)) :=
    (summable_alpha.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have heq : ∀ B : ℕ, tailR B = (∑' b, alpha b) - ∑ b ∈ Finset.range (B + 1), alpha b := by
    intro B
    have hsplit : (∑' b, alpha b) =
        (∑ b ∈ Finset.range (B + 1), alpha b) + ∑' b, (if B < b then alpha b else 0) := by
      have h1 : (fun b : ℕ => alpha b) =
          (fun b => (if b < B + 1 then alpha b else 0) + (if B < b then alpha b else 0)) := by
        ext b
        by_cases h : b < B + 1
        · have hnot : ¬(B < b) := by omega
          simp [h, hnot]
        · have hgt : B < b := by omega
          simp [h, hgt]
      have hs1 : Summable (fun b : ℕ => if b < B + 1 then alpha b else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (B + 1)) fun b hb => by
          simp [Finset.mem_range] at hb; simp [hb]
      have hs2 : Summable (fun b : ℕ => if B < b then alpha b else 0) :=
        summable_alpha.of_nonneg_of_le (fun b => by split_ifs <;> [exact alpha_nonneg b; exact le_rfl])
          (fun b => by split_ifs <;> [exact le_rfl; exact alpha_nonneg b])
      conv_lhs => rw [h1]
      rw [hs1.tsum_add hs2]
      congr 1
      rw [tsum_eq_sum (s := Finset.range (B + 1)) (fun b hb => by simp [Finset.mem_range] at hb; simp [hb])]
      refine Finset.sum_congr rfl fun b hb => by simp [Finset.mem_range.1 hb]
    unfold tailR
    linarith
  have hlim : Tendsto (fun B : ℕ => (∑' b, alpha b) - ∑ b ∈ Finset.range (B + 1), alpha b)
      atTop (𝓝 ((∑' b, alpha b) - (∑' b, alpha b))) := tendsto_const_nhds.sub hsum
  rw [sub_self] at hlim
  exact hlim.congr fun B => (heq B).symm

private lemma partialDensity_eq_card_div (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    S.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  rw [Set.inter_univ, Set.univ_inter]
  have hden : (Set.Iio N).ncard = N := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hnum : (S ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext n; simp [Set.mem_Iio, and_comm]
  rw [hden, hnum]

private lemma partialDensity_h_sub_hB_le (B l N : ℕ) (hN : 1 ≤ N) :
    |{n | erdos_942.h n = l}.partialDensity Set.univ N -
      {n | hB B n = l}.partialDensity Set.univ N| ≤ 1 / (N : ℝ) + tailR B := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  rw [partialDensity_eq_card_div, partialDensity_eq_card_div, ← sub_div, abs_div,
    abs_of_pos hNpos]
  let A := (Finset.range N).filter (fun n => erdos_942.h n = l)
  let C := (Finset.range N).filter (fun n => hB B n = l)
  let D := (Finset.range N).filter (fun n => erdos_942.h n ≠ hB B n)
  have hAC : A.card ≤ C.card + D.card := by
    have hsub : A ⊆ C ∪ D := by
      intro n hn
      simp only [A, C, D, Finset.mem_union, Finset.mem_filter] at hn ⊢
      by_cases heq : erdos_942.h n = hB B n
      · exact Or.inl ⟨hn.1, heq ▸ hn.2⟩
      · exact Or.inr ⟨hn.1, heq⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le C D)
  have hCA : C.card ≤ A.card + D.card := by
    have hsub : C ⊆ A ∪ D := by
      intro n hn
      simp only [A, C, D, Finset.mem_union, Finset.mem_filter] at hn ⊢
      by_cases heq : erdos_942.h n = hB B n
      · exact Or.inl ⟨hn.1, heq.symm ▸ hn.2⟩
      · exact Or.inr ⟨hn.1, heq⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le A D)
  have hD_le : (D.card : ℝ) ≤ 1 + (N : ℝ) * tailR B := by
    have hsub : D ⊆ insert 0 ((Finset.Ico 1 N).filter (fun n => erdos_942.h n ≠ hB B n)) := by
      intro n hn
      simp only [D, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hn ⊢
      by_cases h0 : n = 0
      · exact Or.inl h0
      · exact Or.inr ⟨⟨by omega, hn.1⟩, hn.2⟩
    have hc1 : D.card ≤ 1 + ((Finset.Ico 1 N).filter (fun n => erdos_942.h n ≠ hB B n)).card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    have hc2 : (D.card : ℝ) ≤ 1 + (((Finset.Ico 1 N).filter (fun n => erdos_942.h n ≠ hB B n)).card : ℝ) := by
      exact_mod_cast hc1
    unfold tailR
    linarith [card_h_ne_hB_le B N]
  have habs : |(A.card : ℝ) - (C.card : ℝ)| ≤ (D.card : ℝ) := by
    rw [abs_le]
    have h1 : (A.card : ℝ) ≤ (C.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hAC
    have h2 : (C.card : ℝ) ≤ (A.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hCA
    constructor <;> linarith
  have hnum : |(A.card : ℝ) - (C.card : ℝ)| ≤ 1 + (N : ℝ) * tailR B := habs.trans hD_le
  calc |(A.card : ℝ) - (C.card : ℝ)| / (N : ℝ)
      ≤ (1 + (N : ℝ) * tailR B) / (N : ℝ) := div_le_div_of_nonneg_right hnum hNpos.le
    _ = 1 / (N : ℝ) + tailR B := by rw [add_div, mul_div_cancel_left₀ _ hNpos.ne']

end LimitAndSum

end DensityProof

theorem erdos_942.variants.density :
    ∃ δ : ℕ → ℝ, ∀ l, {n | erdos_942.h n = l}.HasDensity (δ l) ∧
    ∑' l, δ l = 1 := by
  classical
  let deltaB : ℕ → ℕ → ℝ := fun B l => (hB_hasDensity B l).choose
  have hdeltaB : ∀ B l, {n | hB B n = l}.HasDensity (deltaB B l) :=
    fun B l => (hB_hasDensity B l).choose_spec
  -- Cauchyness of deltaB · l
  have hdiffB : ∀ B₁ B₂ l, |deltaB B₁ l - deltaB B₂ l| ≤ tailR B₁ + tailR B₂ := by
    intro B₁ B₂ l
    have hlim : Tendsto (fun N : ℕ =>
        |{n | hB B₁ n = l}.partialDensity Set.univ N -
          {n | hB B₂ n = l}.partialDensity Set.univ N|)
        atTop (𝓝 |deltaB B₁ l - deltaB B₂ l|) :=
      ((hdeltaB B₁ l).sub (hdeltaB B₂ l)).abs
    have hbound : Tendsto (fun N : ℕ => 2 / (N : ℝ) + tailR B₁ + tailR B₂)
        atTop (𝓝 (0 + tailR B₁ + tailR B₂)) := by
      have h0 : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact (h0.add tendsto_const_nhds).add tendsto_const_nhds
    rw [zero_add] at hbound
    refine le_of_tendsto_of_tendsto hlim hbound (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have h1 := partialDensity_h_sub_hB_le B₁ l N hN
    have h2 := partialDensity_h_sub_hB_le B₂ l N hN
    have htri := abs_sub_le ({n | hB B₁ n = l}.partialDensity Set.univ N)
      ({n | erdos_942.h n = l}.partialDensity Set.univ N)
      ({n | hB B₂ n = l}.partialDensity Set.univ N)
    have hcomm : |{n | hB B₁ n = l}.partialDensity Set.univ N -
        {n | erdos_942.h n = l}.partialDensity Set.univ N| =
        |{n | erdos_942.h n = l}.partialDensity Set.univ N -
        {n | hB B₁ n = l}.partialDensity Set.univ N| := abs_sub_comm _ _
    dsimp only
    have h2N : (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
    linarith
  have hcauchy : ∀ l, ∃ d : ℝ, Tendsto (fun B => deltaB B l) atTop (𝓝 d) := by
    intro l
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨B₀, hB₀⟩ := Metric.tendsto_atTop.1 tailR_tendsto (ε / 2) (by positivity)
    refine ⟨B₀, fun B₁ hB₁ B₂ hB₂ => ?_⟩
    rw [Real.dist_eq]
    have h1 : tailR B₁ < ε / 2 := by
      have := hB₀ B₁ hB₁
      rw [_root_.dist_zero_right, Real.norm_of_nonneg (tailR_nonneg B₁)] at this
      exact this
    have h2 : tailR B₂ < ε / 2 := by
      have := hB₀ B₂ hB₂
      rw [_root_.dist_zero_right, Real.norm_of_nonneg (tailR_nonneg B₂)] at this
      exact this
    linarith [hdiffB B₁ B₂ l]
  let δ : ℕ → ℝ := fun l => (hcauchy l).choose
  have hδ_lim : ∀ l, Tendsto (fun B => deltaB B l) atTop (𝓝 (δ l)) :=
    fun l => (hcauchy l).choose_spec
  have hδ_dens : ∀ l, {n | erdos_942.h n = l}.HasDensity (δ l) := by
    intro l
    unfold Set.HasDensity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨B₁, hB₁⟩ := Metric.tendsto_atTop.1 tailR_tendsto (ε / 4) (by positivity)
    obtain ⟨B₂, hB₂⟩ := Metric.tendsto_atTop.1 (hδ_lim l) (ε / 4) (by positivity)
    let B := max B₁ B₂
    have htB : tailR B < ε / 4 := by
      have := hB₁ B (le_max_left _ _)
      rw [_root_.dist_zero_right, Real.norm_of_nonneg (tailR_nonneg B)] at this
      exact this
    have hdB : |deltaB B l - δ l| < ε / 4 := by
      simpa [Real.dist_eq] using hB₂ B (le_max_right _ _)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hdeltaB B l) (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε)
    refine ⟨max N₁ (max N₂ 1), fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNge1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hinvN : 1 / (N : ℝ) < ε / 4 := by
      have hgt : 4 / ε < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN2)
      rw [div_lt_iff₀ hε] at hgt
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h1 := partialDensity_h_sub_hB_le B l N hNge1
    have h2 : |{n | hB B n = l}.partialDensity Set.univ N - deltaB B l| < ε / 4 := by
      simpa [Real.dist_eq] using hN₁ N hN1
    rw [Real.dist_eq]
    have htri := abs_sub_le ({n | erdos_942.h n = l}.partialDensity Set.univ N)
      ({n | hB B n = l}.partialDensity Set.univ N) (δ l)
    have htri2 := abs_sub_le ({n | hB B n = l}.partialDensity Set.univ N) (deltaB B l) (δ l)
    linarith
  -- Now prove ∑' l, δ l = 1
  have hδ_nonneg : ∀ l, 0 ≤ δ l := by
    intro l
    refine ge_of_tendsto (hδ_dens l) (Filter.Eventually.of_forall fun N => ?_)
    unfold Set.partialDensity
    positivity
  have hlim_range : ∀ L : ℕ, Tendsto (fun N : ℕ => ∑ l ∈ Finset.range L,
      {n | erdos_942.h n = l}.partialDensity Set.univ N) atTop
      (𝓝 (∑ l ∈ Finset.range L, δ l)) := by
    intro L
    induction L with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hδ_dens k)
  have hsum_range_le : ∀ L : ℕ, ∑ l ∈ Finset.range L, δ l ≤ 1 := by
    intro L
    have hlim := hlim_range L
    refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    simp_rw [partialDensity_eq_card_div]
    rw [← Finset.sum_div, div_le_one (Nat.cast_pos.2 (by omega : 0 < N))]
    have hdisj : Set.PairwiseDisjoint (Finset.range L : Set ℕ)
        (fun l => (Finset.range N).filter (fun n => erdos_942.h n = l)) := by
      intro l₁ _ l₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((Finset.mem_filter.1 hn₁).2.symm.trans (Finset.mem_filter.1 hn₂).2)
    have hcard : ∑ l ∈ Finset.range L, ((Finset.range N).filter (fun n => erdos_942.h n = l)).card ≤ N := by
      rw [← Finset.card_biUnion hdisj]
      calc ((Finset.range L).biUnion fun l => (Finset.range N).filter (fun n => erdos_942.h n = l)).card
          ≤ (Finset.range N).card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _)
        _ = N := Finset.card_range N
    exact_mod_cast hcard
  have hsum_range_ge : ∀ L : ℕ, 1 ≤ L →
      1 - (∑' b : ℕ, alpha b) / (L : ℝ) ≤ ∑ l ∈ Finset.range L, δ l := by
    intro L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
    have hlim := hlim_range L
    have hlow : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ) - (∑' b : ℕ, alpha b) / (L : ℝ))
        atTop (𝓝 (1 - 0 - (∑' b : ℕ, alpha b) / (L : ℝ))) := by
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact (tendsto_const_nhds.sub h0).sub tendsto_const_nhds
    rw [sub_zero] at hlow
    refine le_of_tendsto_of_tendsto hlow hlim (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    simp_rw [partialDensity_eq_card_div]
    rw [← Finset.sum_div]
    have hdisj : Set.PairwiseDisjoint (Finset.range L : Set ℕ)
        (fun l => (Finset.range N).filter (fun n => erdos_942.h n = l)) := by
      intro l₁ _ l₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((Finset.mem_filter.1 hn₁).2.symm.trans (Finset.mem_filter.1 hn₂).2)
    have hpart : (∑ l ∈ Finset.range L, ((Finset.range N).filter (fun n => erdos_942.h n = l)).card) +
        ((Finset.range N).filter (fun n => L ≤ erdos_942.h n)).card = N := by
      rw [← Finset.card_biUnion hdisj]
      have hunion : ((Finset.range L).biUnion fun l => (Finset.range N).filter (fun n => erdos_942.h n = l)) =
          (Finset.range N).filter (fun n => erdos_942.h n < L) := by
        ext n
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨l, hl, hn, rfl⟩; exact ⟨hn, hl⟩
        · rintro ⟨hn, hl⟩; exact ⟨erdos_942.h n, hl, hn, rfl⟩
      rw [hunion]
      have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := fun n => erdos_942.h n < L)
      simpa [not_lt, Finset.card_range] using hcomp
    have hmarkov : (((Finset.range N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) ≤
        1 + (N : ℝ) * (∑' b : ℕ, alpha b) / (L : ℝ) := by
      have hsub : (Finset.range N).filter (fun n => L ≤ erdos_942.h n) ⊆
          insert 0 ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hn ⊢
        by_cases h0 : n = 0
        · exact Or.inl h0
        · exact Or.inr ⟨⟨by omega, hn.1⟩, hn.2⟩
      have hc1 : ((Finset.range N).filter (fun n => L ≤ erdos_942.h n)).card ≤
          1 + ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card := by
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      have hc2 : (L : ℝ) * (((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) ≤
          ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n : ℝ) := by
        calc (L : ℝ) * (((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ)
            = ∑ _n ∈ (Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n), (L : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ (Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n), (erdos_942.h n : ℝ) :=
                Finset.sum_le_sum fun n hn => by exact_mod_cast (Finset.mem_filter.1 hn).2
          _ ≤ ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      have hc3 : (((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) ≤
          (N : ℝ) * (∑' b : ℕ, alpha b) / (L : ℝ) := by
        rw [le_div_iff₀ hLpos, mul_comm]
        exact hc2.trans (sum_h_le N)
      have hc1' : (((Finset.range N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) ≤
          1 + (((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) := by
        exact_mod_cast hc1
      linarith
    have hpart' : (∑ l ∈ Finset.range L, (((Finset.range N).filter (fun n => erdos_942.h n = l)).card : ℝ)) +
        (((Finset.range N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hpart
    rw [le_div_iff₀ hNpos]
    have hmul_eq : (1 - 1 / (N : ℝ) - (∑' b : ℕ, alpha b) / (L : ℝ)) * (N : ℝ) =
        (N : ℝ) - 1 - (N : ℝ) * (∑' b : ℕ, alpha b) / (L : ℝ) := by
      field_simp
    rw [hmul_eq]
    simp only [Set.mem_ofPred_eq]
    linarith
  have hsum_tendsto : Tendsto (fun L : ℕ => ∑ l ∈ Finset.range L, δ l) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Filter.eventually_atTop.2 ⟨1, hsum_range_ge⟩)
      (Filter.Eventually.of_forall hsum_range_le)
    have h0 : Tendsto (fun L : ℕ => (∑' b : ℕ, alpha b) / (L : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  have htsum : ∑' l, δ l = 1 :=
    ((hasSum_iff_tendsto_nat_of_nonneg hδ_nonneg 1).2 hsum_tendsto).tsum_eq
  exact ⟨δ, fun l => ⟨hδ_dens l, htsum⟩⟩

end Erdos942
