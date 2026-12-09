module feistel_round_ref (
  input wire clk,
  input wire rst,
  input wire [8-1:0] l,
  input wire [8-1:0] r,
  input wire [8-1:0] k,
  output wire [8-1:0] nl,
  output wire [8-1:0] nr
);
  assign nl = r;
  wire [8-1:0] w__0;
  assign w__0 = r + k;
  wire [8-1:0] w__1;
  assign w__1 = l ^ w__0;
  assign nr = w__1;
endmodule
