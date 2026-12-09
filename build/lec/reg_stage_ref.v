module reg_stage_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] in_valid,
  input wire [8-1:0] in_d,
  input wire [1-1:0] out_ready,
  output wire [1-1:0] in_ready,
  output wire [1-1:0] out_valid,
  output wire [8-1:0] out_d
);
  reg [1-1:0] r_v;
  always @(posedge clk) begin
    if (rst) r_v <= 1'd0;
    else if (1'b1) r_v <= w__2;
  end
  reg [8-1:0] r_d;
  always @(posedge clk) begin
    if (rst) r_d <= 8'd0;
    else if (1'b1) r_d <= w__4;
  end
  wire [1-1:0] w__0;
  assign w__0 = r_v ? out_ready : 1'd1;
  assign in_ready = w__0;
  assign out_valid = r_v;
  assign out_d = r_d;
  wire [1-1:0] w__1;
  assign w__1 = out_ready ? in_valid : r_v;
  wire [1-1:0] w__2;
  assign w__2 = r_v ? w__1 : in_valid;
  wire [8-1:0] w__3;
  assign w__3 = out_ready ? in_d : r_d;
  wire [8-1:0] w__4;
  assign w__4 = r_v ? w__3 : in_d;
endmodule
