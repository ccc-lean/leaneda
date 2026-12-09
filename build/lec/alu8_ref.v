module alu8_ref (
  input wire clk,
  input wire rst,
  input wire [2-1:0] op,
  input wire [8-1:0] a,
  input wire [8-1:0] b,
  output wire [8-1:0] y
);
  wire [1-1:0] w__0;
  assign w__0 = op == 2'd0;
  wire [8-1:0] w__1;
  assign w__1 = a + b;
  wire [1-1:0] w__2;
  assign w__2 = op == 2'd1;
  wire [8-1:0] w__3;
  assign w__3 = a - b;
  wire [1-1:0] w__4;
  assign w__4 = op == 2'd2;
  wire [8-1:0] w__5;
  assign w__5 = a & b;
  wire [8-1:0] w__6;
  assign w__6 = a | b;
  wire [8-1:0] w__7;
  assign w__7 = w__4 ? w__5 : w__6;
  wire [8-1:0] w__8;
  assign w__8 = w__2 ? w__3 : w__7;
  wire [8-1:0] w__9;
  assign w__9 = w__0 ? w__1 : w__8;
  assign y = w__9;
endmodule
