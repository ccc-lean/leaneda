module adder_tree_sched_ref (
  input wire clk,
  input wire rst,
  input wire [8-1:0] a,
  input wire [8-1:0] b,
  input wire [8-1:0] c,
  output wire [8-1:0] y
);
  reg [8-1:0] t1_r;
  always @(posedge clk) begin
    if (rst) t1_r <= 8'd0;
    else if (1'b1) t1_r <= w__1;
  end
  wire [8-1:0] w__0;
  assign w__0 = t1_r + c;
  assign y = w__0;
  wire [8-1:0] w__1;
  assign w__1 = a + b;
endmodule
