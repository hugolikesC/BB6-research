import jumps.Strip295
namespace Check295
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem band4 : cover 4 20 0 = true := by decide +kernel
#print axioms band4
end Check295
