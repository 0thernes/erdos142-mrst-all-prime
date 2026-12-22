/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 2/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_2 : List (Nat × Nat × List Part) := [
  (2, 10, [(0, 2, 1), (2, 1, 2), (3, 7, 1), (10, 1, 2), (11, 7, 1)]),
  (6, 9, [(10, 8, 1), (9, 1, 2), (7, 2, 1), (6, 1, 2), (0, 6, 1)]),
  (7, 12, [(13, 5, 1), (12, 1, 2), (8, 4, 1), (7, 1, 2), (0, 7, 1)])
]

theorem shard_2_ok : checkBatch 19 shard_2 = true := by decide +kernel

end MRST.Cert19
