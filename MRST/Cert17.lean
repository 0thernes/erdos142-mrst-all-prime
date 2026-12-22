/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST threshold exclusion for prime p = 17 (zero native_decide). -/
module

public import MRST.Cert17_0
public import MRST.Cert17_1
public import MRST.Cert17_2
public import MRST.Cert17_3
public import MRST.Cert17_4
public import MRST.Cert17_5
public import MRST.Cert17_6
public import MRST.Cert17_7
public import MRST.Cert17_8
public import MRST.Cert17_9
public import MRST.Cert17_10
public import MRST.Cert17_11

@[expose] public section

namespace MRST
open MRST.MiddleKernel MRST.Cert17

private def allShards_17 : List (List (Nat × Nat × List Part)) :=
  [shard_0, shard_1, shard_2, shard_3, shard_4, shard_5, shard_6, shard_7, shard_8, shard_9, shard_10, shard_11]

private theorem covers_17 : coversMaxRun8 17 allShards_17.flatten = true := by decide +kernel

private theorem isPrime_17 : IsPrimeNat 17 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 17 := Nat.le_of_dvd (by decide) hd
  have hchk : ∀ k ≤ 17, k ∣ 17 → k = 1 ∨ k = 17 := by decide
  exact hchk d hle hd

theorem mrst_p17_upper : ∀ H : Nat → Bool, IsAPTransversal 17 (17 * (17 - 1) + 3) H → 17 + 2 ≤ countIcc (17 * (17 - 1) + 3) H := by
  apply upper_from_batches_maxRun8 isPrime_17 (Or.inl rfl) allShards_17 covers_17
  intro b hb
  simp only [allShards_17, List.mem_cons, List.not_mem_nil, or_false] at hb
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
