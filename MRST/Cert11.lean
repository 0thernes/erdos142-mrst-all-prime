/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST threshold exclusion for prime p = 11 (zero native_decide). -/
module

public import MRST.Cert11_0
public import MRST.Cert11_1

@[expose] public section

namespace MRST
open MRST.MiddleKernel MRST.Cert11

private def allShards_11 : List (List (Nat × Nat × List Part)) :=
  [shard_0, shard_1]

private theorem covers_11 : coversAll 11 allShards_11.flatten = true := by decide +kernel

theorem mrst_p11_upper : ∀ H : Nat → Bool, IsAPTransversal 11 (11 * (11 - 1) + 3) H → 11 + 2 ≤ countIcc (11 * (11 - 1) + 3) H := by
  apply upper_from_batches_all (by decide) (by decide) allShards_11 covers_11
  intro b hb
  simp only [allShards_11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact shard_0_ok
  · exact shard_1_ok

end MRST
