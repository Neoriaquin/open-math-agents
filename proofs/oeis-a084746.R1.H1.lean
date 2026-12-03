import OMAReductions.R_oeis_a084746_R1
import Mathlib

/-! A084746, finite range `2 ≤ n ≤ 10`: the least `k` with `n ^ k - k` prime is small
(`k = 2, 1, 1, 2, 1, 2, 1, 2, 3`); primality by `norm_num`. -/

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n h2 h10
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
