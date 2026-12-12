import jumps.Strip295
namespace Check295
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem band5 : cover 5 19 0 = true := by decide +kernel
#print axioms band5
end Check295
