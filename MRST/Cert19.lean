/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST threshold exclusion for prime p = 19 (zero native_decide). -/
module

public import MRST.Cert19_0
public import MRST.Cert19_1
public import MRST.Cert19_2
public import MRST.Cert19_3
public import MRST.Cert19_4
public import MRST.Cert19_5
public import MRST.Cert19_6
public import MRST.Cert19_7
public import MRST.Cert19_8
public import MRST.Cert19_9
public import MRST.Cert19_10
public import MRST.Cert19_11

@[expose] public section

namespace MRST
open MRST.MiddleKernel MRST.Cert19

private def allShards_19 : List (List (Nat × Nat × List Part)) :=
  [shard_0, shard_1, shard_2, shard_3, shard_4, shard_5, shard_6, shard_7, shard_8, shard_9, shard_10, shard_11]

private theorem covers_19 : coversMaxRun8 19 allShards_19.flatten = true := by decide +kernel

private theorem isPrime_19 : IsPrimeNat 19 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 19 := Nat.le_of_dvd (by decide) hd
  have hchk : ∀ k ≤ 19, k ∣ 19 → k = 1 ∨ k = 19 := by decide
  exact hchk d hle hd

theorem mrst_p19_upper : ∀ H : Nat → Bool, IsAPTransversal 19 (19 * (19 - 1) + 3) H → 19 + 2 ≤ countIcc (19 * (19 - 1) + 3) H := by
  apply upper_from_batches_maxRun8 isPrime_19 (Or.inr rfl) allShards_19 covers_19
  intro b hb
  simp only [allShards_19, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_0_ok
  · exact shard_1_ok
  · exact shard_2_ok
  · exact shard_3_ok
  · exact shard_4_ok
  · exact shard_5_ok
  · exact shard_6_ok
  · exact shard_7_ok
  · exact shard_8_ok
  · exact shard_9_ok
  · exact shard_10_ok
  · exact shard_11_ok

end MRST
