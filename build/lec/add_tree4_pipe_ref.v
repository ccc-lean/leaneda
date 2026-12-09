module add_tree4_pipe_ref (
  input wire clk,
  input wire rst,
  input wire [8-1:0] a,
  input wire [8-1:0] b,
  input wire [8-1:0] c,
  input wire [8-1:0] d,
  output wire [8-1:0] y
);
  reg [8-1:0] t1;
  always @(posedge clk) begin
    if (rst) t1 <= 8'd0;
    else if (1'b1) t1 <= w__0;
  end
  reg [8-1:0] t2;
  always @(posedge clk) begin
    if (rst) t2 <= 8'd0;
    else if (1'b1) t2 <= w__1;
  end
  reg [8-1:0] t3;
  always @(posedge clk) begin
    if (rst) t3 <= 8'd0;
    else if (1'b1) t3 <= w__2;
  end
  assign y = t3;
  wire [8-1:0] w__0;
  assign w__0 = a + b;
  wire [8-1:0] w__1;
  assign w__1 = c + d;
  wire [8-1:0] w__2;
  assign w__2 = t1 + t2;
endmodule
