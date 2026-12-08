module reg_stage_sva (
  input logic clk,
  input logic rst,
  input logic in_valid,
  input logic [8-1:0] in_d,
  input logic out_ready,
  input logic in_ready,
  input logic out_valid,
  input logic [8-1:0] out_d
) ;
  // assumption (environment obligation, not checked by stimulus): in_valid && !in_ready |=> in_valid
  assert property (@(posedge clk) rst |=> !out_valid);
  assert property (@(posedge clk) disable iff (rst) (out_valid && !out_ready) |=> out_valid);
  assert property (@(posedge clk) disable iff (rst) (out_valid && !out_ready) |=> $stable(out_d));
endmodule
