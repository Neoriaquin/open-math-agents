import OMAReductions.R_oeis_a250204_R1
import Mathlib

/-! A250204 finite range: for every 1 <= n <= 116 with n % 5 != 4, there is k > 0 with n*6^k+1 prime. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n hn1 hn2 hnmod hn116
  interval_cases n
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨7, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨9, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
