/-
Copyright 2026 The Formal Conjectures Authors.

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

public import FormalConjecturesUtil

/-!
# Erdős Problem 697

*Reference:*
 - [erdosproblems.com/697](https://www.erdosproblems.com/697)
 - [Ha92] Hall, R. R., On some conjectures of Erdős in Astérisque. I. J. Number Theory (1992),
    313--319.
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Erdos697

/-- For each $m$ and $\alpha$, the density of the set of integers which are divisible by
some $d \equiv 1 \pmod{m}$ with $1 < d < \exp (m ^ \alpha)$ exists. -/
@[category research solved, AMS 11]
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  -- The set has period `⌈exp (m ^ α)⌉₊ !`, which every admissible `d` divides.
  refine ⟨_, Nat.hasDensity_of_periodic (Nat.factorial_pos ⌈exp ((m : ℝ) ^ α)⌉₊) fun n ↦ ?_⟩
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ and_congr_right fun hd ↦ ?_
  have hdvd : d ∣ (⌈exp ((m : ℝ) ^ α)⌉₊).factorial :=
    Nat.dvd_factorial (by exact_mod_cast zero_lt_one.trans hd.1) (Nat.lt_ceil.mpr hd.2).le
  exact (Nat.dvd_add_iff_left hdvd).symm

/-- For each $m$ and $\alpha$, $\delta (m, \alpha)$ is the density of the set of integers which are
divisible by some $d \equiv 1 \pmod{m}$ with $1 < d < exp (m ^ \alpha)$ exists. -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

/-- The sum of $\frac{1}{j m + 1}$ over $1 \leq j \leq \exp (m ^ \alpha) / m$ is less than
$\frac{m ^ \alpha + 1}{m}$, by the bound $1 + \log J$ for the harmonic sum. -/
@[category API, AMS 11]
theorem sum_one_div_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
    ∑ j ∈ Finset.Icc 1 ⌊exp ((m : ℝ) ^ α) / m⌋₊, (1 : ℝ) / ((j : ℝ) * m + 1)
      < ((m : ℝ) ^ α + 1) / m := by
  set J := ⌊exp ((m : ℝ) ^ α) / m⌋₊
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < ((m : ℝ) ^ α + 1) / m := by positivity
  rcases Nat.eq_zero_or_pos J with h0 | hJpos
  · simpa [h0] using hpos
  · have hJle : (J : ℝ) ≤ exp ((m : ℝ) ^ α) :=
      (Nat.floor_le (by positivity)).trans (div_le_self (exp_pos _).le (by exact_mod_cast hm))
    have hlog : log J ≤ (m : ℝ) ^ α :=
      (log_le_log (by exact_mod_cast hJpos) hJle).trans_eq (log_exp _)
    calc ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j : ℝ) * m + 1)
        < ∑ j ∈ Finset.Icc 1 J, 1 / (m : ℝ) * (j : ℝ)⁻¹ := by
          refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJpos⟩⟩ fun j hj ↦ ?_
          have hj1 : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          calc 1 / ((j : ℝ) * m + 1) < 1 / ((j : ℝ) * m) :=
                one_div_lt_one_div_of_lt (mul_pos hj1 hm') (lt_add_one _)
            _ = 1 / (m : ℝ) * (j : ℝ)⁻¹ := by rw [one_div, one_div, mul_inv, mul_comm]
      _ = 1 / (m : ℝ) * ((harmonic J : ℚ) : ℝ) := by
          rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ 1 / (m : ℝ) * (1 + (m : ℝ) ^ α) := by
          gcongr
          exact (harmonic_le_one_add_log J).trans (by linarith)
      _ = ((m : ℝ) ^ α + 1) / m := by ring

/-- $\delta < \frac{m ^ \alpha + 1}{m}$. This shows that
$lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ for $\alpha < 1$.
At $m = 0$, both sides are 0, so the strict bound requires $m > 0$. -/
@[category research solved, AMS 11]
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- Each admissible `d` is `j * m + 1` with `1 ≤ j ≤ exp (m ^ α) / m`, and a density is at most
  -- the sum of `1 / d` over the possible divisors.
  refine lt_of_le_of_lt (Nat.le_sum_one_div_of_hasDensity (density_exists m α).choose_spec
    ((Finset.Icc 1 ⌊exp ((m : ℝ) ^ α) / m⌋₊).image (· * m + 1)) ?_) ?_
  · rintro n ⟨d, hd, ⟨hd1, hdB⟩, hdn⟩
    have hd1' : 1 < d := by exact_mod_cast hd1
    obtain ⟨j, hj⟩ : m ∣ d - 1 := (Nat.modEq_iff_dvd' hd1'.le).mp hd.symm
    have hdj : d = j * m + 1 := by
      rw [mul_comm]
      omega
    refine ⟨d, Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩, hdj.symm⟩, hdn⟩
    · rcases Nat.eq_zero_or_pos j with rfl | h <;> omega
    · rw [le_div_iff₀ hm']
      have hlt : ((j * m + 1 : ℕ) : ℝ) < exp (m ^ α) := hdj ▸ hdB
      push_cast at hlt
      linarith
  · rw [Finset.sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h)]
    push_cast
    exact sum_one_div_lt m α hm

/-- Let $\beta = \frac{1}{\log 2}$. Then $lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ if
$\alpha < \beta$. This is proved in [Ha92]. -/
@[category research solved, AMS 11]
theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / log (2 : ℝ)) : Tendsto (δ · α) atTop (𝓝 0) := by
  sorry

/-- $lim_{m\rightarrow\infty} \delta (m, \alpha) = 1$ if $\beta < \alpha$.
This is proved in [Ha92]. -/
@[category research solved, AMS 11]
theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / log (2 : ℝ) < α) : Tendsto (δ · α) atTop (𝓝 1) := by
  sorry

end Erdos697
