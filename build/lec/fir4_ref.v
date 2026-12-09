module fir4_ref (
  input wire clk,
  input wire rst,
  input wire [8-1:0] c0,
  input wire [8-1:0] c1,
  input wire [8-1:0] c2,
  input wire [8-1:0] c3,
  input wire [8-1:0] x0,
  input wire [8-1:0] x1,
  input wire [8-1:0] x2,
  input wire [8-1:0] x3,
  output wire [8-1:0] y
);
  wire [8-1:0] w__0;
  assign w__0 = c0 * x0;
  wire [8-1:0] w__1;
  assign w__1 = c1 * x1;
  wire [8-1:0] w__2;
  assign w__2 = w__0 + w__1;
  wire [8-1:0] w__3;
  assign w__3 = c2 * x2;
  wire [8-1:0] w__4;
  assign w__4 = c3 * x3;
  wire [8-1:0] w__5;
  assign w__5 = w__3 + w__4;
  wire [8-1:0] w__6;
  assign w__6 = w__2 + w__5;
  assign y = w__6;
endmodule
