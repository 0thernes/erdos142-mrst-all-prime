/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 10/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_10 : List (Nat × Nat × List Part) := [
  (4, 11, [(0, 4, 1), (4, 1, 2), (5, 6, 1), (11, 1, 2), (12, 6, 1)]),
  (7, 15, [(16, 2, 1), (15, 1, 2), (8, 7, 1), (7, 1, 2), (0, 7, 1)]),
  (7, 14, [(15, 3, 1), (14, 1, 2), (8, 6, 1), (7, 1, 2), (0, 7, 1)]),
  (8, 16, [(0, 8, 1), (8, 1, 2), (9, 7, 1), (16, 1, 2), (17, 1, 1)])
]

theorem shard_10_ok : checkBatch 19 shard_10 = true := by decide +kernel

end MRST.Cert19
