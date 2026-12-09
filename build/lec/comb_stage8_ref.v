module comb_stage_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] in_valid,
  input wire [8-1:0] in_d,
  output wire [1-1:0] out_valid,
  output wire [8-1:0] out_d
);
  assign out_valid = in_valid;
  wire [8-1:0] w__0;
  assign w__0 = in_d ^ 8'd255;
  assign out_d = w__0;
endmodule
