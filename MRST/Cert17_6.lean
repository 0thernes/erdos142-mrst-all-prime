/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 6/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_6 : List (Nat × Nat × List Part) := [
  (4, 12, [(13, 3, 1), (12, 1, 2), (5, 7, 1), (4, 1, 2), (0, 4, 1)]),
  (8, 12, [(13, 3, 1), (12, 1, 2), (9, 3, 1), (8, 1, 2), (0, 8, 1)]),
  (6, 9, [(10, 6, 1), (9, 1, 2), (7, 2, 1), (6, 1, 2), (0, 6, 1)]),
  (8, 10, [(11, 5, 1), (10, 1, 2), (9, 1, 1), (8, 1, 2), (0, 8, 1)]),
  (8, 9, [(10, 6, 1), (9, 1, 2), (8, 1, 2), (0, 8, 1)])
]

theorem shard_6_ok : checkBatch 17 shard_6 = true := by decide +kernel

end MRST.Cert17
