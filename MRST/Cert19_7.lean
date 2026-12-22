/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 7/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_7 : List (Nat × Nat × List Part) := [
  (3, 10, [(0, 3, 1), (3, 1, 2), (4, 6, 1), (10, 1, 2), (11, 7, 1)]),
  (5, 9, [(10, 8, 1), (9, 1, 2), (6, 3, 1), (5, 1, 2), (0, 5, 1)]),
  (8, 11, [(12, 6, 1), (11, 1, 2), (9, 2, 1), (8, 1, 2), (0, 8, 1)]),
  (8, 17, [(0, 8, 1), (8, 1, 2), (9, 8, 1), (17, 1, 2)])
]

theorem shard_7_ok : checkBatch 19 shard_7 = true := by decide +kernel

end MRST.Cert19
