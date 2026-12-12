import jumps.Strip295
namespace Check295
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem band2 : cover 2 22 0 = true := by decide +kernel
#print axioms band2
end Check295
