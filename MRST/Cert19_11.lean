/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 11/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_11 : List (Nat × Nat × List Part) := [
  (6, 15, [(16, 2, 1), (15, 1, 2), (7, 8, 1), (6, 1, 2), (0, 6, 1)]),
  (4, 10, [(0, 4, 1), (4, 1, 2), (5, 5, 1), (10, 1, 2), (11, 7, 1)]),
  (5, 13, [(14, 4, 1), (13, 1, 2), (6, 7, 1), (5, 1, 2), (0, 5, 1)]),
  (8, 10, [(11, 7, 1), (10, 1, 2), (9, 1, 1), (8, 1, 2), (0, 8, 1)])
]

theorem shard_11_ok : checkBatch 19 shard_11 = true := by decide +kernel

end MRST.Cert19
