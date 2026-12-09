module fir4_sched_ref (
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
  reg [8-1:0] m1_r;
  always @(posedge clk) begin
    if (rst) m1_r <= 8'd0;
    else if (1'b1) m1_r <= w__3;
  end
  reg [8-1:0] m2_r;
  always @(posedge clk) begin
    if (rst) m2_r <= 8'd0;
    else if (1'b1) m2_r <= w__4;
  end
  reg [8-1:0] m3_r;
  always @(posedge clk) begin
    if (rst) m3_r <= 8'd0;
    else if (1'b1) m3_r <= w__5;
  end
  reg [8-1:0] m4_r;
  always @(posedge clk) begin
    if (rst) m4_r <= 8'd0;
    else if (1'b1) m4_r <= w__6;
  end
  wire [8-1:0] w__0;
  assign w__0 = m1_r + m2_r;
  wire [8-1:0] w__1;
  assign w__1 = m3_r + m4_r;
  wire [8-1:0] w__2;
  assign w__2 = w__0 + w__1;
  assign y = w__2;
  wire [8-1:0] w__3;
  assign w__3 = c0 * x0;
  wire [8-1:0] w__4;
  assign w__4 = c1 * x1;
  wire [8-1:0] w__5;
  assign w__5 = c2 * x2;
  wire [8-1:0] w__6;
  assign w__6 = c3 * x3;
endmodule
