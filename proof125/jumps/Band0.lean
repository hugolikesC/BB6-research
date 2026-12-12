import jumps.Strip295
namespace Check295
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem band0 : cover 0 20 0 = true := by decide +kernel
#print axioms band0
end Check295
